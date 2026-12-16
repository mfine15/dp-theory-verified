# Revision Notes: Response to `REFEREE_FABLE.md` (DP Open Problem #26)

This document records the point-by-point revisions made to [`SOLUTION.md`](./SOLUTION.md) and [`verify.py`](./verify.py) in response to every P0, P1, and P2 finding in [`REFEREE_FABLE.md`](./REFEREE_FABLE.md). `REFEREE_FABLE.md` was left untouched.

---

## Summary of Reframing

The document has been reframed honestly around its two genuinely new contributions:
1. **Part 1 (Edge-DP Densest Subgraph):** Closing the information-theoretic $\sqrt{\log n}$ vs. $\log n$ gap via an elementary half-page one-vertex-removal lower bound (**Theorem 1.1**, complemented in the small-$\varepsilon$ approximate-DP regime $\delta \in (\varepsilon^2, \varepsilon/\log(1/\delta))$ by **Theorem 1.2**) and a sharpened pure-DP Size-Penalized Exponential Mechanism (**Theorem 1.3**), pinning down the sharp pure-DP rate $\Theta(\frac{\log(n\varepsilon)}{\varepsilon})$.
2. **Part 3 (Bounded-Arboricity Spectral Approximation):** The pure-DP Degree-Sum Synthetic Graph (**Theorem 3.2**), now tightened via simultaneous forest orientation and linear Laplacian decomposition to $\min\{2\Delta, (6+3\sqrt{2})\sqrt{a\Delta}\} + \frac{4\ln(n/\gamma)}{\varepsilon}$, closing the arboricity gap for $a \le \lfloor 1/(5\varepsilon) \rfloor$ (with $\varepsilon = O(1)$ and the known-$\Delta$ empty-graph fallback), paired with **Theorem 3.3** and **Theorem 3.1(a)**.

Part 2 (Maximum Matching) is explicitly reframed as an attributed synthesis of recent prior results (`arXiv:2501.00926`, `arXiv:2407.17619`, `arXiv:2409.17623`, `arXiv:2512.15981`) together with three isolated refinements (including the repaired hybrid SVT schedule in Theorem 2.3(2)).

---

## P0 Findings (All Resolved)

### P0-1. False "in particular" corollary and false "e.g." parameters in Theorem 1.1
- **Fix in `SOLUTION.md`:**
  - Deleted the false `"e.g., N >= 2^(45 alpha) and eps >= 100 alpha ln N / N"` clause and the overbroad `"every eps in [C log n / n, 1] and every delta <= n^-c"` claim (both in the theorem and in the Section 1 summary table).
  - Stated the exact verified parameter regimes:
    - **Theorem 1.1 Corollary 1 (Sharp Pure-DP Law):** For every $\alpha \ge 1$, $n \ge 16 e^2 \alpha$, and $\varepsilon \in [\frac{16 e^2 \alpha}{n}, \frac{1}{2}\ln(\frac{n}{16\alpha})]$, $\beta \ge \frac{\ln(n\varepsilon/(16\alpha))}{13\alpha\varepsilon} = \Omega(\frac{\log(n\varepsilon/\alpha)}{\alpha\varepsilon})$, matching the sharpened **Theorem 1.3** upper bound $O(\frac{\log(\min(n, n\varepsilon+2)) + \log(1/\gamma)}{\varepsilon})$ to yield $\Theta(\frac{\log(n\varepsilon)}{\varepsilon})$ for constant $\alpha \ge 1$.
    - **Theorem 1.1 Corollary 2 & Theorem 1.2 (Approximate DP):** Restricted the $\Omega(\frac{\log n}{\varepsilon})$ corollary to $\varepsilon \in [n^{-1+c'}, c''\log n]$ and $\delta \le \varepsilon(e^\varepsilon-1)n^{-c}$ (Theorem 1.1) and to $\varepsilon \in [n^{-1+c'}, 1]$, $\delta \le \varepsilon n^{-c}$ (Theorem 1.2, with the proved sufficient condition $\frac{N\varepsilon}{\log_2 N} \ge 6 \cdot 2^{40\alpha}$).
  - Added an explicit remark demonstrating why neither $\varepsilon \ge n^{-1+c'}$ nor $\delta \le \varepsilon n^{-c}$ can be dropped (edge-sampling at $\delta = n^{-1/2}, \varepsilon = n^{-0.9}$ and sharpened Theorem 1.3 at $\varepsilon = C\log n / n$).
- **Fix in `verify.py`:** Check 2 verifies Corollary 1 across the full $[\frac{16 e^2\alpha}{n}, \frac{1}{2}\ln(\frac{n}{16\alpha})]$ interval; Check 3 verifies Theorem 1.2's sufficient condition $\frac{N\varepsilon}{\log_2 N} \ge 6\cdot 2^{40\alpha}$; Check 4 verifies Theorem 1.3's $o(n)$ bound at $\varepsilon = 10\ln n / n$.

### P0-2. False Proposition 1.2b and elementary one-vertex-removal proof
- **Fix in `SOLUTION.md`:**
  - Retracted and deleted the false Proposition 1.2b claim that the full $\binom{V}{k}$ clique family cannot beat $\sqrt{\log(1/\delta)/\varepsilon}$ under $(\varepsilon,\delta)$-DP.
  - Replaced the main densest-subgraph lower bound (**Theorem 1.1**) with the elementary half-page one-vertex-removal proof on uniform $k$-cliques, giving exact Eq. (1)–(2) and closed-form Eq. (3) $\beta > \frac{1}{13\alpha\varepsilon}\ln\min(\frac{n\varepsilon}{16\alpha}, \frac{\varepsilon(e^\varepsilon-1)}{4\alpha\delta})$ with $1/\alpha$ dependence, $\alpha$ up to $n^c$, and $\varepsilon$ up to $c\log n$ (strictly dominating old Theorem 1.2(1), which was removed).
  - Explained accurately in a remark that earlier proofs lost a factor of $k$ by moving a whole clique ($\binom{k}{2}$ edits) rather than one vertex ($k-1$ edits, analogous to Henzinger–Sricharan–Zhu `arXiv:2402.18020` Thm 6), and that PTR only breaks *well-separated packings* $\mathcal{F} \subseteq \binom{V}{k}$.
  - Retained the bipartite $\mathrm{Beta}(1,\lambda)$-fingerprinting proof specifically as **Theorem 1.2** for the complementary small-$\varepsilon$ regime $\delta \in (\varepsilon^2, \varepsilon/\log(1/\delta))$ where Theorem 1.1 is vacuous.
- **Fix in `verify.py`:** Check 2 verifies Eq. (1) by full exact enumeration ($n=11$) on Stage-2 SPEM across 27 settings, plus Eq. (2)–(3) across pure/approx/large-$\varepsilon$/large-$\alpha$ regimes; Check 3 explicitly verifies the complementary $\delta = 10^{-70} \gg \varepsilon^2 = 10^{-80}$ regime where Theorem 1.2 applies.

### P0-3. Broken Theorem 2.3(2) mechanism ($\gamma^{-3/2}$ instead of $1/\sqrt{\gamma}$)
- **Fix in `SOLUTION.md`:**
  - Replaced the broken purely geometric initial threshold $\tau_1 = \lceil (2E+2)/\gamma \rceil$ with the repaired **hybrid additive-then-geometric** threshold schedule $\tau_0 = 0$, $\tau_{j+1} = \tau_j + \max(D, \gamma\tau_j)$ ($D = 2E + 2$) with non-circular budget cap $K_{\max} = \lceil \frac{2\ln n + 4}{\gamma} \rceil$.
  - Proved $K \le K_{\max}$ cleanly (additive phase $\le \lceil 1/\gamma \rceil$ halts, geometric phase $\le \lceil \frac{\ln(n/2)}{\ln(1+\gamma)} \rceil$ halts) and proved $|\hat\nu_t - \nu(G_t)| \le \gamma\nu(G_t) + (3+\gamma)E + 2$ for every $j \in \{0, \dots, K\}$ (including $j = 0$), restoring the $1/\sqrt{\gamma}$ scaling under $(\varepsilon,\delta)$-DP (and $1/\gamma$ under pure $\varepsilon$-DP).
  - Dropped the misleading `"strictly improving"` wording, noting that the $1/\gamma \to 1/\sqrt{\gamma}$ reduction comes from relaxing pure $\varepsilon$-DP to $(\varepsilon,\delta)$-DP via advanced composition.
- **Fix in `verify.py`:** Check 7 simulates the repaired hybrid schedule across 25 runs for each $\gamma \in \{0.2, 0.1, 0.05, 0.02\}$ (100 runs total) on adversarial $j = 0$ plateau streams ($\tau_1 - 1$), confirms $0/100$ violations and verifies the schedule-formula scaling $D(0.02)/D(0.2) \approx 3.18$ (matching $1/\sqrt{\gamma} \approx 3.16$). *(Round-2 correction: the Round-1 rising stream stopped at $T = 60{,}000 < D/\gamma$ and never reached the geometric phase; Round 2 extended Check 7 Part 2B past $5D/\gamma$ across deterministic rising and random monotone streams firing $3$–$6+$ geometric halts.)*

### P0-4. Undisclosed prior work in Part 2
- **Fix in `SOLUTION.md`:**
  - Explicitly disclosed and attributed every prior Part 2 result in both Section 1 (Summary Table) and Section 5:
    - **Proposition 2.1** attributed to Dinitz–Li–Liu–Zhou (`arXiv:2501.00926`, §4.1 & Thm 18), claiming only the constant tightening $e^{4\varepsilon} \to e^\varepsilon$ and explicit $(k, s)$ dependence.
    - **Theorem 2.2(1)** attributed to Aryanfard–Henzinger–Saulpic–Sricharan (*Proc. ACM Manag. Data*, May 2026, `arXiv:2512.15981`, Thm 1 & Lemma 3), claiming only explicit $\varepsilon^{-3/4}$ scaling and zero-no-op dummy edges.
    - **Theorem 2.2(2)** attributed to Epasto–Liu–Mukherjee–Zhou (APPROX/RANDOM 2025, `arXiv:2407.17619`, Thm 8.1) and Raskhodnikova–Steiner (`arXiv:2409.17623`, Cor. 5.8), claiming only the unified $(\varepsilon,\delta)$-DP presentation with zero no-ops.
    - **Theorem 2.3(1) & 2.3(3)** attributed directly to `arXiv:2512.15981` (Lemma 6 & Cor. 1) and `arXiv:2409.17623` (Table 1 of `2512.15981`).

---

## P1 Findings (All Resolved)

### P1-1. Part 3 tightness false for large $\varepsilon$, and $\Delta < \frac{\log n}{\varepsilon}$ fallback
- **Fix in `SOLUTION.md`:** Restricted the Part 3 sharpness conclusion explicitly to $\varepsilon = O(1)$ (explaining that randomized response achieves $O(1/n)$ error at $\varepsilon = 4\ln n$). Added **Corollary 3.2a(1)** explicitly stating the known-$\Delta$ two-case mechanism (outputting $\emptyset$ when $\Delta \le \frac{4\ln(n/\gamma)}{\varepsilon}$) while clearly distinguishing it from the parameter-free Theorem 3.2 mechanism.

### P1-2. Tightening $O(a\sqrt{\Delta}) \to O(\sqrt{a\Delta})$ and restating the residual gap
- **Fix in `SOLUTION.md`:**
  - Adopted the simultaneous-orientation Schur test in **Theorem 3.2**, proving $\|A_G\|_{\mathrm{op}} \le 2\sqrt{a\Delta}$, and further simplified the noise and $\Delta$ terms via linearity of the degree-sum Laplacian $L_{\mathrm{ds}}(\eta)$ ($\|L_{\mathrm{ds}}(\eta)\|_{\mathrm{op}} \le 2Z_{\max}$ and $\|L_{\mathrm{ds}}(d) - L_G\|_{\mathrm{op}} \le 2\Delta$, both exact), yielding
    $$\|L_{\tilde G} - L_G\|_{\mathrm{op}} \;\le\; \min\!\big\{2\Delta,\; (6 + 3\sqrt{2})\sqrt{a\Delta}\big\} + 2 Z_{\max}.$$
  - Restated the residual gap accurately: the gap is **closed** for $a \le \lfloor 1/(5\varepsilon) \rfloor$ (with $\varepsilon = O(1)$), and for $\varepsilon = \Theta(1)$ with large $a \gg 1$ the residual gap between $O(\sqrt{a\Delta})$ and $\Omega(\sqrt{\Delta})$ is a factor of $\sqrt{a}$.
- **Fix in `verify.py`:** Check 9 tests $\|A_G\|_{\mathrm{op}} \le 2\sqrt{a\Delta}$ and the tightened bound on $K_{a, 40-a}$ ($a \in \{1, 2, 4, 6\}$) and random $a$-forest unions, and verifies exact tightness of both $2 Z_{\max}$ (on $G = \emptyset$) and $2\Delta$ (on a perfect matching).

### P1-3. Missing prior results in Part 3
- **Fix in `SOLUTION.md`:**
  - Disclosed both spectral results from **Fan et al. (`arXiv:2607.18846`)**: (i) their $\tilde O((n\Delta)^{1/4}/\sqrt{\varepsilon})$ upper bound, with the exact crossover $a \ll \frac{1}{\varepsilon}\sqrt{n/\Delta}$ and $\varepsilon \gg \frac{\log^2 n}{\sqrt{n\Delta}}$ in Corollary 3.2a(2); and (ii) Theorem 3/61 ($\Omega(\sqrt{n})$ hidden-star lower bound for arbitrary matrices), credited directly as the $a=1, \Delta=\Theta(n)$ case of Theorem 3.3(1).
  - Added **Liu–Meng (`arXiv:2611.19538`, Nov 2026)** ($\Theta(\frac{n\log n}{\varepsilon\gamma})$ tight weighted mixed cuts) to Section 2 and the summary table.
  - Credited **Eliáš et al. (`arXiv:2611.06670`, Thm 38)** for $\Omega(n)$ mixed cuts on weighted stars, specifying Theorem 3.1(a)'s novelty as unweighted $\Delta=1, a=1$ matchings and the $\Omega(dn)$ tradeoff.
  - Corrected the unweighted additive cut rate in the table and Section 6 to $\tilde\Theta(\sqrt{mn/\varepsilon})$ (Eliáš et al., SODA 2020; restated in `arXiv:2309.17330` §1), distinguishing it from the weighted rate $\tilde\Theta(\sqrt{mn}/\varepsilon)$, and disclosed that Theorem 3.1(b) is weaker by $\sqrt{1/\varepsilon}$ once $m \gtrsim n/\varepsilon$.

### P1-4. Other inaccurate statements
- **Theorem 1.2(1) cap:** Old Theorem 1.2(1) was superseded and removed (new Theorem 1.1 strictly dominates it in every parameter and never exceeds $n/2$ since $t < n/(16\alpha)$ is proved automatically).
- **Theorem 3.3(2) $\log(1/\delta)$ vs. $\log(\varepsilon/\delta)$:** Corrected both statement and proof to $K = \min(n, \lfloor (e^\varepsilon - 1)/\delta \rfloor)$, giving $\Omega(\min\{\Delta, \frac{\min\{\log n, \log_+((e^\varepsilon - 1)/\delta)\}}{\varepsilon}\})$ (vacuous when $\varepsilon \ll \delta$, matching edge sampling), verified in Check 10 of `verify.py`.
- **Central explicit matching `"TIGHT"` label:** Removed `"TIGHT"` from the summary table and clarified that no non-trivial central upper bound without local decoding beats the trivial complete graph $b = n - 1$.
- **Intermediate $\delta$ ($n^{-o(1)} \le \delta \ll 1$):** Added explicitly to the Part 1 Residual Open Questions (and summary table), noting the $\Omega(\frac{\log(1/\delta)}{\varepsilon})$ vs. pure-DP $O(\frac{\log n}{\varepsilon})$ gap *(Round-2 correction: replaced the unsupported $O(\frac{\sqrt{\log n\log(1/\delta)}}{\varepsilon})$ upper bound with Theorem 1.3's $O(\frac{\log n}{\varepsilon})$).*

### P1-5. Hardening `verify.py` against mutations & vacuous tests
- **Fix in `verify.py` & `SOLUTION.md` Section 7:**
  - Rewrote Section 7 to accurately describe the exact verification scope.
  - Added non-vacuous checks across all 10 suites, including: (i) full $n=11$ exact SPEM verification of Theorem 1.1; (ii) nonempty bad sets ($\mathcal{B} \neq \emptyset$, 792 bad sets on $n=10$ $K_8$, plus exact $n=200$ binomial-class checks catching both sign flip and $\Delta/5$); (iii) real utility bounds for SVT Parts 1 & 2 catching both `noise * 1e6`, `SVT never fires`, and the old broken geometric schedule; (iv) direct Grothendieck inequality check in Theorem 3.1(b); (v) exact tightness checks for $2 Z_{\max}$ and $2\Delta$ in Theorem 3.2; and (vi) Theorem 3.3(2) packing check including $\varepsilon \ll \delta$.
  - Ran an 8-case mutation test covering all 6 mutations from `REFEREE_FABLE.md` plus `2*Delta -> 1.5*Delta` and the old broken Part 2 geometric schedule: **all 8/8 mutations failed as expected**.

---

## P2 Findings & Citation Audit (All Resolved)

1. **Theorem 1.3 constant (`2n` vs. `3n`):** Resolved cleanly in sharpened Theorem 1.3 with exact matching constants $\frac{4\ln(2\min(n,\max(1,en\varepsilon))) + 6\ln(4/\gamma)}{\varepsilon}$ proved line by line.
2. **Theorem 3.3(1) leaving class $\Delta$:** Fixed by setting $|W| = \Delta$ ($a' + \Delta \le 2\Delta \le n$), keeping max degree strictly $\le \Delta$, with bound $\frac{\sqrt{a'\Delta}(1-\delta')}{e^{\varepsilon'}+1}$.
3. **Continual-release neighbor relation:** Distinguished replacement event-level DP (where an insertion-only swap changes $\nu(G_t)$ by at most $1$ and a fully dynamic replacement changes $\nu(G_t)$ by at most $2$) from insert/delete-vs-no-op DP (sensitivity $1$), and updated Part 3's Gaussian/Laplace scales accordingly.
4. **Theorem 2.2 Part 2 vertex count:** Fixed `"only 4 vertices"` to `"only 5 vertices {a_{i,c}, b_{i,c}, v_{i,c}, w_{i,c,0}, w_{i,c,1}} without no-ops (or 3 vertices if no-ops are allowed)"` and updated the vertex threshold to $n \ge 10 r$.
5. **$\log(\varepsilon/\delta)$ vs. $\log(\varepsilon/(\delta\log(1/\delta)))$:** Made the summary table and Theorems 1.1–1.2 consistent verbatim.
6. **"Sparsifier" terminology:** Renamed Theorem 3.2's dense weighted complete graph to **spectral approximation / Degree-Sum Synthetic Graph**.
7. **Leftover $n - 2Ks$ vertices in Theorem 3.1(a):** Explicitly defined $R_{\mathrm{rem}}$, included block-to-$R_{\mathrm{rem}}$ edges in $C_{\mathrm{cross}}$ (each crossing with probability $1/2$), and tested $n = 2Ks + 5$ in Check 8 of `verify.py`.
8. **"Strictly worse than $\sqrt{n}$":** Qualified to constant $\varepsilon = \Theta(1)$ (`strictly larger than \tilde\Theta(\sqrt{n})`).
9. **Graph classes ("trees" $\to$ "forests"):** Replaced `"trees"` with `"forests"` throughout Part 3.
10. **Tone & Citations:** Removed all prose exclamation marks, `"completely resolved"`, `"precisely"`, `"strictly improving"`, and `"Every citation below was verified directly"`. Removed the unverified `"SODA 2027"` venue for `arXiv:2607.18846`; separated `arXiv:2406.02156` (June 2024) from SODA 2024 (`arXiv:2309.17330`); added *Proc. ACM Manag. Data* (May 2026) to `arXiv:2512.15981`; added `arXiv:2507.14835` to Peng–Xu (COLT 2025); and added the three missing papers (`arXiv:2407.17619`, `arXiv:2611.19538`, and `arXiv:2508.02182`).

---

## Round-2 Polish Summary (Response to `REFEREE_FABLE_R2.md`)

Every remaining finding and suggestion in [`REFEREE_FABLE_R2.md`](./REFEREE_FABLE_R2.md) (which reported **0 P0s** and MINOR REVISION) has been addressed:

| Item | Summary of Fix | Exact File & Line Changes |
|---|---|---|
| **R2-1 (P1)** | Relabeled `arXiv:2508.02182`'s $(1, O((1+1/\varepsilon)\sqrt{n}))$ algorithm (Thm 1.7, Alg. 10) as **exponential-time, one-round $\varepsilon$-LEDP**, removed it from the polynomial-time list in Part 1 Open Question (i), and corrected its lower bound citation to $\Omega(\varphi^{-1}\sqrt{\varepsilon^{-1}\log n})$ (per `REFEREE_FABLE_R2.md` §4). | `SOLUTION.md`: L15, L30, L195 |
| **R2-2 (P1)** | Replaced the false `"general-graph \tilde\Omega(\sqrt{n}/\varepsilon) rate"` wording with `"the general-graph \tilde O(\sqrt{n}/\varepsilon) Gaussian baseline and the \Omega(\sqrt{n}) barrier at constant \varepsilon"`. | `SOLUTION.md`: L9, L303 |
| **R2-3 (P1)** | Replaced the unsupported intermediate-$\delta$ upper bound $O(\frac{\sqrt{\log n\log(1/\delta)}}{\varepsilon})$ with Theorem 1.3's pure-DP upper bound $O(\frac{\log n}{\varepsilon})$ (noting `arXiv:2308.10316` Thm 19 gives $O(\frac{\sqrt{\log n\log(n/\delta)}}{\varepsilon}) = \Omega(\frac{\log n}{\varepsilon})$). | `SOLUTION.md`: L15, L196; `REVISION_NOTES.md`: L76 |
| **R2-4 (P1)** | Tightened `verify.py` docstring, Section 7, and `REVISION_NOTES.md` to match actual coverage; removed leftover scratch comments and the meaningless `B1 >= 2*E1 + 2 - 1500` assertion in Check 7; added end-to-end Theorem 1.3 Stage 1 + Stage 2 tests exercising both $\tau \le 1/\varepsilon$ (`"V"`) and $\tau > 1/\varepsilon$ (`"SPEM"`) branches plus Stage-1 sensitivity $\Delta_1(\rho^*) \le 1/2$; extended Check 7 Part 2B past $5D/\gamma$ on deterministic rising ($\gamma \in \{0.5, 0.25\}$) and random monotone ($\gamma = 0.5$) streams firing $3$–$6+$ geometric-phase halts (catching both deleting and $5\times$-inflating the geometric step); accurately labeled the $D(0.02)/D(0.2) = 3.18$ check as verifying the schedule formula on the $j=0$ plateau. | `verify.py`: L2–8, L381–592, L736–930, L1221; `SOLUTION.md`: L437–442; `REVISION_NOTES.md`: L41 |
| **R2-5 (P2)** | Updated `arXiv:2611.06670` Thm 38 attribution from $\Omega(n)$ to $\Omega((1-\gamma)\min\{n^{3/2}/\varepsilon, n/(\varepsilon\gamma)\})$ (in particular, $\Omega(n/\varepsilon)$ at constant $\gamma$ on weighted stars). | `SOLUTION.md`: L17, L46, L309 |
| **R2-6(1) (P2)** | Fixed Theorem 2.2 proof constant for $\varepsilon \in (1/5, 1]$: $\varepsilon' = r\varepsilon \le 1$ gives $\frac{3/4}{3(e+1)} > \frac{1}{15}$ in both Parts 1 and 2. | `SOLUTION.md`: L244, L246 |
| **R2-6(2) (P2)** | Distinguished Theorem 3.3(2)'s probability-$\ge 1/2$ lower bound ($d/4$) from its expected-error lower bound ($d/8$ via Markov's inequality) in both statement and proof. | `SOLUTION.md`: L405–406, L420 |
| **R2-6(3) (P2)** | Made Theorem 3.1(a)'s expectation quantifier explicitly uniform over $S$: $\mathbb{E}_{\tilde G}[\max_{S \subseteq V}(|w_{\tilde G}(S) - w_G(S)| - \gamma w_G(S))] \le \beta$, and propagated $\beta(\tilde G)$ through the proof. | `SOLUTION.md`: L314, L339–341 |
| **R2-6(4) (P2)** | Stated explicitly in Corollary 3.2a(2) that Fan et al. (`arXiv:2607.18846`) is $(\varepsilon,\delta)$-DP whereas Theorem 3.2 is pure $\varepsilon$-DP. | `SOLUTION.md`: L373 |
| **R2-6(5) (P2)** | Changed `"matching the 1/(e^\varepsilon + 1) decay"` to `"consistent with the 1/(e^\varepsilon + 1) decay"`. | `SOLUTION.md`: L428 |
| **§2.2 note** | Added explicit one-sentence conversion from Theorem 1.3's high-probability bound to an in-expectation $(1, O(\frac{\log(n\varepsilon)}{\varepsilon}))$ guarantee via $\gamma = 1/(n\varepsilon)$ (costing $< \frac{1}{2\varepsilon}$ extra), directly matching Theorem 1.1. | `SOLUTION.md`: L114, L192 |
| **§2.4 opt.** | Adopted the exact diagonal cancellation identity $L_{\mathrm{ds}}(d) - L_G = \frac{2m}{n}I - \frac{1}{n}(d\mathbf{1}^T + \mathbf{1}d^T) + A_G$ in Theorem 3.2, tightening the arboricity constant from $6 + 3\sqrt{2} \approx 10.24$ to **$2 + 3\sqrt{2} \approx 6.24$** and verifying the identity to $10^{-11}$ across all test graphs in Check 9. | `SOLUTION.md`: L9, L17, L366, L368, L385–393, L442; `verify.py`: L1049–1070 |
