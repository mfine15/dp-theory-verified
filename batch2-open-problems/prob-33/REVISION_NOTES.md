# Revision Notes — Open Problem #33 (Round 2 Response to `REFEREE_FABLE.md`)

This document details our point-by-point revisions to [`SOLUTION.md`](./SOLUTION.md) and [`verify.py`](./verify.py) addressing every P0, P1, P2, and literature-audit finding in [`REFEREE_FABLE.md`](./REFEREE_FABLE.md).

---

## P0 Fixes (False Statements & Missing Prior Art)

### P0-1. Tightness regime, mean-estimation `min` cap, and withdrawal of "complete characterization"
- **Changes in `SOLUTION.md`:**
  - Withdrew `"SUBSTANTIALLY SOLVED"` and `"complete combinatorial characterization"` from the Executive Verdict and theorem headings.
  - Restored the `min` cap on both lower and upper bounds across **Theorem 2.4(1)–(3)**, in particular fixing Item 2 (Mean Estimation) to
    $$\Omega\!\left(\frac{1}{n}\min\!\left(\nu_k(G),\, \frac{\sqrt{\nu_k(G)}}{\varepsilon + \sqrt{\delta}}\right)\right) \;\le\; \mathrm{Err}_{\mathrm{mean}}(G; k, \varepsilon, \delta) \;\le\; O\!\left(\min\!\left(\frac{1}{2},\, \frac{\sqrt{\tau_k^*(G)}}{\varepsilon n}\right)\right).$$
  - Explicitly qualified tightness to **$k = O(1)$** and **$\varepsilon \ge c/\sqrt{\nu_k(G)}$** (with $\delta \le c_0 \varepsilon^2$) for summation/mean, and **$\nu_k(G) \ge C\log D / \varepsilon^2$** for heavy hitters, and added the same $\varepsilon \ge c n^{-\alpha/2}$ qualification to **Corollary 2.5(2)**.
  - Added an explicit **Remark on the Small-$\varepsilon$ Regime** documenting both counterexamples: (1) $K_N$ with $L = N^{2/3}$ pendant leaves at $\varepsilon = 1/L$ (where ignoring leaves beats the unmodified protocol by $N^{1/3}$), and (2) the **broom vs. spider** tree pair (same $n$ and $\nu_1 = L \pm 1$, error $O(n^{2/3})$ vs. $\Omega(n)$ via leg group privacy), showing component sizes $|C_j|$ must enter at small $\varepsilon$. Added this as **Open Question 1** in Section 5.
- **Verification in `verify.py`:** Test 2f numerically checks the $K_N + N^{2/3}$ leaves separation (`1.41e6` vs `1.91e4`).

### P0-2. Theorem 2.6(2) standard-gossip residual variance bound & reversed intermediate inequality
- **Changes in `SOLUTION.md`:**
  - Replaced the unconditional `min` in **Theorem 2.6(2)** with the explicit piecewise bound $B_{\mathrm{corr}}(G, r)$: $\sqrt{d_{\max}/(e r)}$ for all $r \ge 1$, and $\sqrt{\mu_2(G)}(1 - \gamma(G))^r$ **only when $r \ge \frac{1}{2\gamma(G)}$** (more precisely $(2r+1)\gamma(G) \ge 1$).
  - Fixed the reversed intermediate inequality in the proof: showed directly that the exact maximizer $t^* = \frac{1}{\alpha(2r+1)}$ of $f(t) = t(1 - \alpha t)^{2r}$ gives
    $$f(t^*) = \frac{1}{2r\alpha}\left(1 - \frac{1}{2r+1}\right)^{2r+1} < \frac{1}{2 e r \alpha} = \frac{d_{\max}}{e r} \qquad (\forall r \ge 1).$$
  - Also made the transient local-noise term $n\sigma_{\mathrm{loc}}(1-\gamma)^r$ and the $k$-dependent floor $E_{\mathrm{cent}} = 2\sqrt{\frac{n}{n-k}}\frac{\sqrt{\ln(1.25/\delta)}}{\varepsilon}$ explicit so the inequality holds cleanly for all $r \ge 1$ and all $k < \kappa(G)$.
- **Verification in `verify.py`:** Test 3 asserts the exact peak bound and $d_{\max}/(er)$ for all $r \ge 1$, restricts $\mu_2(1-\gamma)^{2r}$ to $r \ge 1/(2\gamma)$, and stress-tests **$C_{100}$** and **$K_{1000}$ at $r = 1$** (confirming the old buggy bound was violated on $K_{1000}$ while the corrected bound holds).

### P0-3. Theorem 2.6(3) gossip lower bounds repaired
- **Changes in `SOLUTION.md`:**
  - Removed `"matching the Chebyshev polynomial and conductance bottleneck lower bounds"` from the Executive Verdict and Theorem 2.6(3) title.
  - Kept and proved the **Light-Cone Bound** cleanly (disjoint $r$-hop balls of diameter endpoints $a, b$ force some endpoint to miss $\ge n/2$ nodes, giving worst-case error $\ge n/4$).
  - Restricted the **Chebyshev lower bound** strictly to **spectrum-oblivious** polynomial methods $p_r(W)$ (knowing only $\lambda_2, \dots, \lambda_n \in [0, 1-\gamma]$), deriving the exact bound $(T_r(\frac{1+\gamma}{1-\gamma}))^{-1} \ge e^{-2r\sqrt{\gamma}/(1-\gamma)}$, and explicitly contrasting it with exact finite-time consensus via graph-specific minimal polynomials on $C_n$ (citing Montijano–Montijano–Sagués, `arXiv:1111.4825`).
  - Restricted the **Conductance lower bound** strictly to **bounded-weight** doubly-stochastic Markovian gossip $(W_t)_{uv} \le c/d_{\max}$ (proving $r = \Omega(1/\tilde{\phi}(G))$, which equals $\Omega(1/\phi(G))$ on $d$-regular graphs), and explicitly noting the **$K_m \times K_2$** 2-round counterexample when edge weights are unconstrained.
- **Verification in `verify.py`:** Test 3 verifies both necessity counterexamples ($C_{30}$ exact consensus in 15 rounds; $K_{50} \times K_2$ exact averaging in 2 rounds), and Test 5 checks both the lower and upper bounds on $1/T_r(\frac{1+\gamma}{1-\gamma})$.

### P0-4. Prominent citation & novelty framing for closest prior work
- **Changes in `SOLUTION.md`:**
  - Prominently cited **Ghazi, Kumar, Manurangsi, Wang** (*Differential Privacy on Trust Graphs*, ITCS 2025, `arXiv:2410.12045`) in the Executive Verdict, Literature Survey (row 1), Section 2.2, and Theorem 2.4's protocol construction, explicitly crediting them for the fractional hitting-set LP template, the infinitely-divisible symmetric NegBin modular-masking protocol over $\mathbb{Z}_M$ with constant $2\Delta^2\mathrm{OPT}_{\mathrm{LP}}/\varepsilon^2$, and the packing-number lower-bound approach. Clearly framed our novel Part-1 contributions as the cut-based $k$-collusion channel family $\mathcal{C}_k(G)$, the inductive submodular uncrossing duality (Lemma 2.1), the Graph-Transcript Factorization + sharp Le Cam interactive lower bounds (Lemmas 2.2–2.3, Theorem 2.4), and heavy hitters.
  - Prominently cited **Beimel, Nissim, Omri** (CRYPTO 2008, `arXiv:1103.2626`, Sec. 5 / Lemma 5.1) for the foundational lonely-party neighborhood-separation lower-bound principle, and clarified **Chan, Shi, Song** (ESA 2012) directly beside Theorem 2.4 for round-independent $\Omega(\sqrt{n})$ sparse-graph lower bounds extending to $(\varepsilon, \delta)$-DP.

---

## P1 Fixes (Proof Gaps, Corollaries, Attributions, & Hardened Verification)

- **P1-1 (Summation lower bound proof gaps):**
  1. Restricted **Theorem 2.4** to **$k \ge 1$** (explicitly noting $k = 0$ has empty coalition view and zero error).
  2. Covered **all $\varepsilon \in (0, 1]$** (specifically $\varepsilon \in (1/8, 1]$ and $\theta > 1/256$) via Case 3: under the uniform prior $H_0$, Lemma 2.2(1) gives conditional independence of $x_{u_1}, \dots, x_{u_{m'}}$ given $V$, yielding $\mathbb{E}[\sigma^2(V)] \ge \frac{1-\theta}{4}m'$, followed by an explicit symmetrization + fourth-moment Hölder step proving $\mathbb{E}|\hat{s} - S(x)| \ge \frac{1-\theta}{2\sqrt{10}}\sqrt{m'}$.
  3. Handled **$m' < 256$** cleanly via Case 1: Central DP group privacy on the singleton coalition $S = \{v^*\}$ ($|S| = 1 \le k$) yields $\Omega(\min(n-1, 1/\varepsilon)) = \Omega(\min(\nu_k(G), \frac{\sqrt{\nu_k(G)}}{\varepsilon+\sqrt{\delta}}))$.
  4. Replaced the imprecise Chebyshev `0.9` step in Case 2 ($m' \ge 256, \theta \le 1/256$) with exact one-sided **Cantelli** bounds ($\Pr[E_b^c] \le 1/5$), yielding failure probability $\ge \frac{3/5 - 0.354}{2} > 0.123$ and error $> 0.03\,\gamma m'$.
- **P1-2 (Corollary 2.5(1) edge case & expansion/transition wording):**
  - Replaced $k < \kappa(G)$ with **$k < \min(\kappa(G),\, n/2)$**, explicitly noting $\nu_k(K_n) = \lfloor \frac{n}{n-k}\rfloor$ and the $K_4, k=2$ boundary ($\nu_2(K_4) = 2$).
  - Removed the vacuous `k < ceil(h_V(G))` remark.
  - Qualified the one-step Central-to-Local phase transition to graphs with $\kappa(G) = d_{\max}(G) < n/2$, noting gradual growth when $\kappa(G) < d_{\max}(G)$.
  - Verified Corollary 2.5(1) and the $K_4$ boundary in `verify.py` Test 1.
- **P1-3 (Shuffle-model attribution & domain):**
  - Removed the false shuffle-model separation from the Executive Verdict and Corollary 2.5(2).
  - Accurately attributed the $\tilde{\Theta}(n^{1/6}/\varepsilon^{2/3})$ single-message **real-valued** summation rate to **Balle, Bell, Gascón, Nissim (CRYPTO 2019, `arXiv:1903.02837`)**, while crediting **Cheu et al. (EUROCRYPT 2019, `arXiv:1808.01394`)** for binary summation (central-type accuracy) and $O(\sqrt{n})$ single-message real summation.
- **P1-4 (Theorem 2.6(1) per-node vs. node-averaged RMSE):**
  - Explicitly defined $\mathrm{RMSE}_{\mathrm{avg}}^{\mathrm{mean}}$ and $\mathrm{RMSE}_{\max}^{\mathrm{mean}}$ at the start of Section 2.4.
  - Corrected Theorem 2.6(1) to state the $\frac{1}{2}(1-\gamma)^r$ bias upper bound for $\mathrm{RMSE}_{\mathrm{avg}}^{\mathrm{mean}}$ and the $\frac{\sqrt{n}}{2}(1-\gamma)^r$ bias upper bound for $\mathrm{RMSE}_{\max}^{\mathrm{mean}}$, using $\le$/$\ge$ rather than an unqualified $\Theta$ (noting delocalized $\psi_2$ for bias attainment).
- **P1-5 (Common-output hypothesis in Theorem 3.1):**
  - Explicitly required **common-output** protocols (every party learns $\hat{z}$, and in the $t=0$ broadcast model $\hat{z}$ is part of the public transcript) in Section 3.1 and Theorem 3.1, explaining why STOC 2022 (`2108.07664`) needs it while CRYPTO 2025 (`2502.15629`) in Regime III holds even for single-output protocols.
- **P1-6 (Accurate quoting & $\{-1,+1\}^n$ conversion for 2-party CDP theorems):**
  - Fixed the domain of both STOC 2022 and CRYPTO 2025 to **$\{-1, +1\}^n \times \{-1, +1\}^n$**.
  - Updated **Part B** to convert $\{0,1\}^n$ embeddings ($\mathrm{IP}_m, \mathrm{MAJ}_m, Q_m$) to $\{-1,+1\}^n$ via $\langle u, v \rangle = 4\langle a, b \rangle - 2\|a\|_1 - 2\|b\|_1 + n$ (and $2Q_m - 4\|a\|_1 - 4\|b\|_1 + n$ for $Q_m$) with public $\mathrm{DLap}(e^{-\varepsilon})$ releases of $\|a\|_1, \|b\|_1$, explicitly accounting for $(2\varepsilon, \delta)$ composition, factor $4$ error inflation, and the $0.0005$ confidence budget ($0.9995 \to 0.999$).
  - Fixed CRYPTO 2025's $\delta$ from $n^{-3}$ to **$\frac{1}{3n}$** and removed the spurious $\log n$ factor from STOC 2022's error bound ($\frac{\sqrt{n}}{c e^{c\varepsilon}}$).
  - Verified all $\{-1,+1\}^n$ identities in `verify.py` Test 4a.
- **P1-7 (Scalar summation contrast):**
  - Rewrote the scalar summation contrast in Section 3.1 to distinguish **zero cryptographic barrier in $n$** from the Part-1 **$\Omega(\min(\nu_t, \sqrt{\nu_t}/\varepsilon))$ information-theoretic barrier in $m$** when $\kappa_{\mathrm{eff}}(G) \le t$ (overcome by KA + masking), and added *"Does $o(\sqrt{m}/\varepsilon)$-error broadcast scalar summation imply Key Agreement?"* as **Open Question 4** in Section 5.
- **P1-8 (Hardened, mutation-sensitive `verify.py`):**
  - Replaced every vacuous check:
    - **Test 2c:** Added an **exact joint-view pure $(\varepsilon, 0)$-DP enumerator** on $C_4$ ($S=\{0\}, M=3, \varepsilon=0.7$, all $y_u$ public) with an explicit negative test verifying that placing all noise on node 0 yields `inf` privacy loss, plus an exact $M=101$ component-sum convolution test verifying $W_C = 1.0$ gives exact $\varepsilon$ while infeasible $W_C = 0.9$ strictly exceeds $\varepsilon$.
    - **Test 2d:** Implemented actual Round-1 pairwise edge-mask exchange over $\mathbb{Z}_M$ + bottom-up BFS spanning-tree aggregation, asserting both exact mask cancellation and modular ring containment `0 <= y_u < M` (removing `% M` now fails immediately).
    - **Test 4b:** Replaced the unused `n_big` loop with **actual end-to-end Shamir BGW execution across all $n \in \{10, 50, 200\}$ bits** for $(m=3, t=1)$ and $(m=5, t=2)$, asserting exact algebraic reconstruction `est == true_ip + sum(etas)` and confirming `true_ip` scales linearly with $n$ while RMSE stays constant $O(1/\varepsilon)$ (replacing `n_lengths` with `[0, -7, 10**100]` fails immediately).
    - **Test 5:** Replaced the hard-coded `if/else` trichotomy with real algorithmic checks: Edmonds–Karp vertex-splitting **Menger paths + additive secret-splitting** against all coalitions $|T| \le t$ (Regime I), explicit **vertex-cut cross-edge containment** (Regime II), and **balanced partition** checks (Regime III).
  - Verified via an in-memory mutation harness that all four mutations (`n_lengths = [0, -7, 10**100]`, `use_mod=False`, all noise on node 0, and infeasible $W_C = 0.9$) are killed.
- **P1-9 & Literature Audit:**
  - Added and accurately framed **Kortsarz–Nutov (`arXiv:1210.4728`)** (source location), **DECOR (`arXiv:2405.01031`, Theorem 6, $a_q(G)$)**, **GOPA (`arXiv:2006.07218`)**, **Muffliato (`arXiv:2206.05091`)** + **Berthier–Bach–Gaillard (`arXiv:1805.08531`)**, **Balle et al. (`arXiv:1903.02837`)**, **Montijano–Montijano–Sagués (`arXiv:1111.4825`)**, and recent related work **Sabater–Ben Mokhtar–Ramon (PoPETs 2026, `arXiv:2506.03746`)**, **Li et al. (NeurIPS 2025, `arXiv:2510.19934`)**, and **Ghazi et al. (FOCS 2023, `arXiv:2301.00104`)**.
  - Updated `2510.17480` venue to **ICLR 2026**, fixed `2505.19969` to its single current title, and revised `2509.04710` to a vision paper (not a "systematic taxonomy"). Did not cite withdrawn `2304.07239`.

---

## P2 Fixes (Minor Technical Refinements)

1. **P2-1 (Sharp Lemma 2.3):** Proved the exact sharp bound $\mathrm{LC}(P_1, P_0) \le t^2 + (1 - t^2)\delta$ via the identity $t^2(c+b) + (1-t^2)b - \frac{(tc+b)^2}{c+b} = \frac{bc(1-t)^2}{c+b} \ge 0$, with exact attainment for all $(\varepsilon, \delta)$ verified in `verify.py` Test 2a.
2. **P2-2 (Integrality gap $\ge 2$):** Noted $\tau_{(n-1)/2}^*(K_n)/\nu_{(n-1)/2}(K_n) = \frac{2n}{n+1} \to 2$ for odd cliques $K_n$, updated Open Question 2 to $\sup_{G,k} \tau_k^*(G)/\nu_k(G) \ge 2$, and added $K_9$ ($1.80$) to `verify.py` Test 1.
3. **P2-3 (Public randomness $\rho$):** Included $\rho$ in $\mathrm{View}(S_j)$ and Lemma 2.2(2), using the exact identity $\mathbb{E}_\rho[\mathrm{LC}(\tilde{P}_{1|\rho}, \tilde{P}_{0|\rho})] = \mathrm{LC}(P_{j,1}, P_{j,0}) \le t^2 + (1-t^2)\delta$.
4. **P2-4 (Heavy hitters dummy symbol & Fano decoding):** Replaced dummy symbol $0 \notin [D]$ with legal symbol $1 \in [D]$ (planting over $\mathcal{A} = \{2, \dots, D\}$), handled $D < C_2$ by binary summation reduction, and added the complete Bernstein + union-bound + Markov + Fano decoding proof.
5. **P2-5 (Wrap-around tail & quantified $\beta$):** Quantified $\beta \in (0, 1)$ directly in Theorem 2.4(1)'s RMSE bound $(1+\beta)\frac{\sqrt{2\tau_k^*(G)}}{\varepsilon}$ with explicit modulus $M$, proved via the exact MGF bound $\mathbb{E}[e^{(\varepsilon/2)Y^+}] = (1 + e^{-\varepsilon/2})^{\tau_k^*} \le 2^{\tau_k^*}$.
6. **P2-6 (Fixed-point scaling on $[0,1]^n$):** Added explicit fixed-point scaling ($Q = \lceil n \rceil$, privacy parameter $\varepsilon/Q$, modulus $M$, exact pure $(\varepsilon, 0)$-DP) in Theorem 2.4's proof and tested it in `verify.py` Test 2e.
7. **P2-7 (Regime I $m$-dependence for $Q_m$):** Clarified in Executive Verdict, Theorem 3.1, and Part A that Regime I error is $O(\Delta_f/\varepsilon)$ independent of $n$ ($O(1/\varepsilon)$ independent of $m$ for $\mathrm{IP}_m, \mathrm{MAJ}_m$, and $O(m/\varepsilon)$ for $Q_m$ where $\Delta_{Q_m} = 2m-1$).
8. **P2-8 ($t = 0$ disambiguation):** Clearly separated private P2P ($t \ge 1$ for non-trivial coalitions; $t=0$ trivially in Regime I) from public broadcast / external-eavesdropper ($\kappa_{\mathrm{eff}} = 0$, $t \ge 0$ in Regime II).
9. **P2-9 ("Effective resistance" misnomer):** Renamed $R_{\max}^{(k)}(G)$ to **$k$-resilient maximum diagonal Laplacian pseudoinverse**, explicitly distinguishing $(L_{G'}^+)_{uu}$ from pairwise effective resistance $R_{\mathrm{eff}}(u, v)$.
10. **P2-10 (Motivation for linear gossip):** Added a clear motivation box at the start of Section 2.4 explaining why linear gossip matters alongside Theorem 2.4's spanning-tree protocol.
11. **P2-11 (Round-count notation):** Changed upper-bound round counts in Theorem 2.6(2) and the Executive Verdict from $\Theta(\cdot)$ to $O(\cdot)$.


---

## Round-2 Polish Summary (Response to `REFEREE_FABLE_R2.md`)

This final polish pass resolves all 4 P1 items, all 11 P2 items, and all `verify.py` hardening / stability findings from [`REFEREE_FABLE_R2.md`](./REFEREE_FABLE_R2.md) without modifying `REFEREE_FABLE.md` or `REFEREE_FABLE_R2.md`.

### Round-2 P1 Fixes
- **R2-1 (Theorem 2.6(1) $\delta \gg \varepsilon$ & $r \ge 1$):**
  - Added the hypothesis **$\delta \le c_0 \varepsilon^2$** (and $r \ge 1$, explicitly noting $r = 0$ exchanges no messages) to **Theorem 2.6(1)** (`SOLUTION.md` L257–261), its proof (`SOLUTION.md` L281), and **Executive Verdict item 2** (`SOLUTION.md` L7), eliminating the false $\sigma = \Omega(\sqrt{\ln(1/\delta)}/\varepsilon)$ claim at large $\delta$.
- **R2-2 (Theorem 3.1 Part B small-$\varepsilon$ conversion):**
  - Changed the Hamming-weight release in **Part B** (`SOLUTION.md` L352–359) from $\mathrm{DLap}(e^{-\varepsilon})$ to fixed level **$\varepsilon_0 = 10$**: both noises are identically $0$ except with probability $\le \frac{4 e^{-10}}{1 + e^{-10}} < 1.82 \times 10^{-4} < 0.0005$, giving **exact error $4\alpha$** ($2\alpha$ for $Q_m$) with **zero additive $O(1/\varepsilon)$ overhead** across all $\varepsilon > 0$ (including arbitrarily small $\varepsilon$). Updated composition accounting to $(\varepsilon + 10, \delta)$-CDP in Parts B, C, and D (`SOLUTION.md` L357–375), with $e^{c(\varepsilon+10)} = e^{10c} e^{c\varepsilon}$ absorbed into $c'$.
- **R2-3 (Four bibliography rows & finite-time consensus attribution):**
  - Fixed all four rows in Section 1 (`SOLUTION.md` L28, L34, L45–47):
    - `arXiv:2301.00104`: **Ghazi, Ilango, Kamath, Kumar, Manurangsi** (removed Moshkovitz, L28).
    - `arXiv:2510.19934`: *Mitigating Privacy-Utility Trade-off in Decentralized Federated Learning via $f$-Differential Privacy* (L34).
    - `arXiv:1210.4728`: *Approximating Source Location and Star Survivable Network Problems* (L45).
    - `arXiv:1111.4825`: *Chebyshev Polynomials in Distributed Consensus Applications* (L46), added dedicated row crediting **Sundaram & Hadjicostis (ACC 2007)** and **Yuan, Stan, Shi, Gonçalves (CDC 2009)** for minimal-polynomial finite-time consensus (L47), and updated **Theorem 2.6(3)** (`SOLUTION.md` L276) accordingly.
- **R2-4 (Section 4 & `verify.py` honesty, hardening, & seed stability):**
  - Reconciled **Section 4** (`SOLUTION.md` L384–393) and `verify.py`'s docstring (`verify.py` L1–17) strictly with what `verify.py` executes: removed the false `w = (0.3, 0.3, 0.3, 0.3)` violation claim at $M = 3$ (clearly distinguishing the $C_4, M=3$ enumerator from the separate $M=101$ component-sum convolution at $W_C = 0.9$, loss `0.7931 > 0.7`), fixed `$K_{100}$` to `$K_{1000}$` (`SOLUTION.md` L391).
  - Added **genuine broom-vs.-spider tests** (`verify.py` L556–582, L765–807): `build_broom` and `build_spider` verify exact equal $n$ and $\nu_1 = \tau_1^* = L$ on $(n=11, L=4)$ and $(n=25, L=5)$ (including non-divisible leg padding), execute the real ignore-leaves pairwise-mask NegBin protocol on the broom's 21-vertex spine, and check asymptotic separation at $a \in \{0.75, 1.0\}$.
  - Added an **exact deterministic Shamir $t$-privacy check over $\mathbb{F}_7$** calling the exact runtime `shamir_share` function over all $7^t$ random tapes and all $t$-subsets for $(m=3, t=1)$ and $(m=5, t=2)$ (`verify.py` L1136–1165), plus the $\varepsilon_0 = 10$ Hamming-weight release check (`verify.py` L1090–1092).
  - Hardened `verify.py` so **all three privacy-destroying mutations** from `REFEREE_FABLE_R2.md` (plus degree-0 and degree-$(t-1)$ Shamir sharing, and removed `% M`) fail immediately:
    1. All noise on node 0 in Test 2d (both via `weights` and inside `run_pairwise_negbin_protocol`): caught by static component-weight LP check (`verify.py` L681–685) and runtime per-component noise variance check (`verify.py` L704–724).
    2. Every edge mask replaced by public constant `7`: caught by per-node $\mathbb{Z}_M$ mask-offset randomization & quartile coverage checks (`verify.py` L709–735).
    3. All BGW noise drawn by a single party: caught by per-coalition honest-party noise variance checks across all $|T| = t$ coalitions and per-party variance checks (`verify.py` L1236–1249).
  - Eliminated Test 4 BGW flakiness by raising `trials_bgw` to `240` (with 40 full $n$-bit circuit trials per `(m, t, n_bits)`, Horner evaluation, and pooled RMSE check, `verify.py` L1171–1261): verified **40/40 BGW seeds** and **30/30 NegBin seeds** pass cleanly, and `python3 verify.py` exits `0` in ~2.8 s.

### Round-2 P2 Fixes (All 11 Items + DECOR Note)
1. **P2-1 (Public broadcast model):** Added **Corollary 2.5(3)** (`SOLUTION.md` L238) deriving the $\Omega(\min(n, \frac{\sqrt{n}}{\varepsilon+\sqrt{\delta}}))$ public-broadcast lower bound from Lemma 2.2 on singletons (cf. Chan–Shi–Song, ESA 2012); updated Section 3.1 (`SOLUTION.md` L319) and Open Question 4 (`SOLUTION.md` L402) to cite it instead of misapplying Theorem 2.4's $\nu_t(G)$ formula to broadcast.
2. **P2-2 (2-party parameter regimes):** Explicitly stated **$\delta \le 1/n^2$** (large $n$) for STOC 2022 (`arXiv:2108.07664`) and **$\varepsilon \le \log^{0.9} n$** (large $n$; $\varepsilon \le \frac{1}{2}\log^{0.9} n$ for our $\{0,1\}^n$ conversion so $\varepsilon + 10 \le \log^{0.9} n$) for CRYPTO 2025 (`arXiv:2502.15629`, Thm 1.3 / Thm 5.3) across Executive Verdict (L13–14), Survey (L26–27), Theorem 3.1 table (L331–332), and Parts B/C/D (L359, L365, L373–374).
3. **P2-3 (Sharp IT bound in Part D):** Updated Part D (`SOLUTION.md` L368, L375) from $\Omega_\varepsilon(\sqrt{n}/\log n)$ to the sharp **$\Omega_\varepsilon(\sqrt{n})$** constant-confidence lower bound of Haitner–Mazor–Silbak–Tsfadia (STOC 2022), noting it tightens McGregor et al. (FOCS 2010).
4. **P2-4 (Executive Verdict `< n/2`):** Added `< n/2` to the sharp one-step transition condition in Executive Verdict item 1 (`SOLUTION.md` L6): `$\kappa(G) = d_{\max}(G) < n/2$`.
5. **P2-5 (Source-location paths wording):** Clarified in Section 2.2 (`SOLUTION.md` L74) that the $k+1$ paths from $v \in V \setminus H$ to $H$ must be **pairwise vertex-disjoint except at $v$** (distinct endpoints in $H$, matching $\hat{\kappa}$-source location).
6. **P2-6 (Uniform wrap-around tail & constant-output trigger):** Updated $M$ to use $\tau_k^*(G)\ln 4$, evaluated the MGF at **$s = 3\varepsilon/4$** giving $\beta^3$ decay and uniform bound $(M+n)^2 \Pr[|Z| \ge M/2 - n] \le \beta^2 \frac{2\tau}{\varepsilon^2}$ for all $\varepsilon \in (0, 1], \beta \in (0, 1)$ (via $\sup_{\beta \in (0,1)} \beta\ln^2(1/\beta) = 4e^{-2} < 1$), and updated the constant-output rule trigger to $(1+\beta)\frac{\sqrt{2\tau_k^*(G)}}{\varepsilon} \ge \frac{n}{2}$ (`SOLUTION.md` L137, L208–209, L221–227).
7. **P2-7 (Unambiguous $B_{\mathrm{corr}}$):** Rewrote $B_{\mathrm{corr}}(G, r)$ in Theorem 2.6(2) (`SOLUTION.md` L267) as $\sqrt{d_{\max}/(er)}$ for $1 \le r < \frac{1}{2\gamma(G)}$ and $\min(\sqrt{d_{\max}/(er)},\, \sqrt{\mu_2(G)}(1-\gamma(G))^r)$ for $r \ge \frac{1}{2\gamma(G)}$.
8. **P2-8 (Broom leaf count & spider padding):** Fixed the broom to a path of length $n - L$ with **$L - 1$ pendant leaves** (giving **exact $L$ leaves**) and explicitly specified spider leg-length padding ($\lfloor(n-1)/L\rfloor$ or $\lceil(n-1)/L\rceil$ summing to $n-1$, with padded vertices fixed to $0$), plus sharpness across $a \in (1/2, 1]$ (`SOLUTION.md` L154–156).
9. **P2-9 (Corollary 2.5(2) endpoints):** Stated $\alpha = 0$ (cycle $C_n$ non-tree or path $P_n$ with $L=2$ leaves), $\alpha \in (0, 1)$ (trees $T_{n,L}$ with $L = \lceil n^\alpha \rceil \in [2, n-1]$ leaves), and $\alpha = 1$ (star $K_{1,n-1}$ with $L = n-1$ leaves) separately (`SOLUTION.md` L233–236).
10. **P2-10 ($k = 1$ constant-ratio wording):** Replaced the unsupported "exact constant ratio for $k = 1$" with the exact proved statement: **exact LP equality $\tau_1^*(G) = \nu_1(G)$ when $k = 1$ and $\kappa(G) = 1$** (and $\tau_1^*(G) = \frac{n}{n-1}\nu_1(G)$ when $\kappa(G) \ge 2$) (`SOLUTION.md` L6, L139).
11. **P2-11 (Case 3 threshold wording):** Replaced `covering all $\varepsilon \in (1/8, 1]$` with `covering all $\varepsilon \in (2\operatorname{artanh}(1/16), 1] \supset [0.13, 1]$` (`SOLUTION.md` L182).
- *Additional minor clarification:* Explicitly noted that DECOR's $a_q(G) = \min_{|S|=q}\mu_2(G \setminus S)$ deletes *exactly* $q$ vertices, whereas our $a_k(G) := \min_{|S| \le k}\mu_2(G \setminus S)$ minimizes over *at most* $k$ deletions (`SOLUTION.md` L252).
