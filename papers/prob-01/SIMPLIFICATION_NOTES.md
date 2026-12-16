# Simplification & Tightening Notes (`paper.tex` vs. `SOLUTION.md`)

**Compiled Manuscript:** `paper.pdf` — **19 pages** (compiled cleanly with `/opt/homebrew/bin/tectonic paper.tex`, exit code `0`, zero errors, zero undefined references/citations, zero overfull `\hbox` warnings).

---

## 1. Summary of Quantitative Improvements

Every single main bound in `SOLUTION.md` was strictly tightened without sacrificing rigor, while simultaneously unifying and shortening the proofs:

| Result | `SOLUTION.md` | Tightened `paper.tex` | Improvement |
| :--- | :--- | :--- | :--- |
| **Core Lemma** (tripartite odd $k = 2r+1$) | Separate Lemma 1 ($k=3$) & Lemma 2 (odd $k$), Rademacher simple hypergraphs: $O(k^{5/2} \sqrt{m} \, d^{k/4} \log^{5/2} d)$ | **Single unified Lemma 3.1** (direct weighted Gaussians): $28 \, d^{k/4} \ln(2 d^r) \le 14 k \, d^{k/4} \log d$ | **Shaved $k^{3/2} \log^{3/2} d$**, unified Lemmas 1 & 2 into one proof, explicit constant $28$ |
| **Theorem 1** ($k=3$ weighted degree-4 SoS Gaussian width) | $O(d^{3/4} \log^3 d)$ | **$64 \, d^{3/4} \ln(2d)$** | **Shaved $\log^2 d$** + explicit constant $64$ |
| **Corollary 1** (semi-random 3-XOR strong refutation) | Simple: $O\!\bigl(\frac{d^{3/2}\log^5 d + \ln(1/\delta_{\mathrm{fail}})}{\varepsilon^2}\bigr)$; Multi: $O\!\bigl(\frac{d^{3/2}\log^6 d + \ln(1/\delta_{\mathrm{fail}})}{\varepsilon^2}\bigr)$ | **Unified (simple & multi):** $O\!\bigl(\frac{d^{3/2} \log^2 d + \ln(1/\delta_{\mathrm{fail}})}{\varepsilon^2}\bigr)$ | **Shaved $\log^4 d$** (multi-hypergraphs) / **$\log^3 d$** (simple hypergraphs); unified into one 4-line proof |
| **Theorem 2** ($k=3$ DP $\ell_\infty$ marginal release) | $O\!\left(\frac{d^{3/4}\log^{9/2} d \sqrt{\log(1/\delta)} + d^{3/4}\log^{7/2} d \, L_\delta + \log^{3/2} d \sqrt{\log((\log d)/\beta)} \, L_\delta}{\varepsilon \alpha^2}\right)$, where $L_\delta = \sqrt{\log(1/\delta)\log((\log d)/\delta)}$ | $O\!\left(\frac{\sqrt{\log(1/\delta)}}{\varepsilon \alpha^2}\left(d^{3/4}\log^{5/2} d + (\alpha \log^{3/2} d + \sqrt{\log d})\sqrt{\log((\log d)/\beta)}\right)\right)$ | **Shaved $\log^2 d$** from the leading $d^{3/4}$ term; **upgraded $\delta$-dependence from $\log(1/\delta)$ to $\sqrt{\log(1/\delta)}$** (eliminating $L_\delta$ and extending $\delta \in (0, 1/4)$ to $\delta \in (0, 1/2)$) |
| **Theorem 3(1)** (odd $k = 2r+1$ weighted SoS width) | $O(k^3 e^k d^{k/4} \log^3 d)$ | **$62 \, e^{k/2} d^{k/4} \ln(2 d^r) = O(k e^{k/2} d^{k/4} \log d)$** | **Shaved $k^2 e^{k/2} \log^2 d$** + explicit constant $62$ |
| **Theorem 3(2)** (semi-random odd $k$-XOR refutation) | Multi: $O\!\bigl(\frac{k^6 e^{2k} d^{k/2}\log^6 d + \ln(1/\delta_{\mathrm{fail}})}{\varepsilon^2}\bigr)$; Simple: $O\!\bigl(\frac{k^5 e^k d^{k/2}\log^5 d + \ln(1/\delta_{\mathrm{fail}})}{\varepsilon^2}\bigr)$ | **Unified (simple & multi):** $O\!\bigl(\frac{k^2 e^k d^{k/2} \log^2 d + \ln(1/\delta_{\mathrm{fail}})}{\varepsilon^2}\bigr)$ | **Shaved $k^4 e^k \log^4 d$** (multi) / **$k^3 \log^3 d$** (simple) |
| **Theorem 3(3)** (odd $k$ DP $\ell_\infty$ marginal release) | $O\!\left(\frac{k^{9/2} e^k d^{k/4}\log^{9/2} d \sqrt{\log(1/\delta)} + k^{7/2} e^k d^{k/4}\log^{7/2} d \, L_{\delta,k} + k^{3/2}\log^{3/2} d \sqrt{\log((k\log d)/\beta)} L_{\delta,k}}{\varepsilon \alpha^2}\right)$ | $O\!\left(\frac{\sqrt{\log(1/\delta)}}{\varepsilon \alpha^2}\left(k^{5/2} e^{k/2} d^{k/4}\log^{5/2} d + (\alpha k^{3/2}\log^{3/2} d + \sqrt{k\log d})\sqrt{\log((k\log d)/\beta)}\right)\right)$ | **Shaved $k^2 e^{k/2} \log^2 d$** AND **upgraded $\delta$-dependence from $\log(1/\delta)$ to $\sqrt{\log(1/\delta)}$** |

---

## 2. Detailed Breakdown of Every Structural Simplification & Tightening

### 2.1 Direct Weighted Gaussian Analysis (Eliminating Weight Bucketing & Integral Reduction)
- **What `SOLUTION.md` did:** Partitioned the Gaussian weights $W_e$ into a tail cutoff $W_e \le d^{-5}$ (or $d^{-2k}$) plus $R = \Theta(k \log d)$ dyadic buckets $E_r$, applied the layer-cake integral Gaussian-to-Rademacher reduction ($C_g = \int_0^\infty \sqrt{\Pr[|g| \ge t]}\,dt$) on each bucket, invoked an unweighted Rademacher hypergraph lemma, and summed over $R$ buckets via Cauchy–Schwarz—losing a factor of $\sqrt{R} = \Theta(\sqrt{k \log d})$.
- **What `paper.tex` does (Lemma 3.1):** Works **directly** on the weighted independent Gaussian tensor $\widetilde{G}_{abc} \sim \mathcal{N}(0, W_{abc})$ ($\sum W_{abc} \le 1$) with weighted pair/vertex degree thresholds $D = d^{-k/2}$ and $L = d^{-1/2}$.
  - **Eliminates:** Tail weight cutoff $E_{\mathrm{tail}}$, all $R$ dyadic weight buckets $E_r$, the integral Gaussian-to-Rademacher reduction $C_g$, and the small-$m$ case split.
  - **Gains:** Shaves $\sqrt{k \log d}$ directly and makes $A^{(a)}$ a rectangular **Matrix Gaussian Series** (see §2.4 below).

### 2.2 Weighted SoS Cauchy–Schwarz with $\alpha_a = d_a + 1/d$ (Eliminating Mode-$A$ Degree Bucketing)
- **What `SOLUTION.md` did:** Partitioned active mode-$A$ vertices into $J = \lceil 2r \log_2 d \rceil + 1 = \Theta(k \log d)$ dyadic degree buckets $A_j$, ran unweighted SoS Cauchy–Schwarz inside each bucket, bounded each bucket conservatively via $s_j \le d$ and $m_j \le m$, and summed over all $J$ buckets—losing a full factor of $J = \Theta(k \log d)$.
- **What `paper.tex` does (Lemma 3.1, Part B):** Applies a **single** weighted degree-$4r$ SoS Cauchy–Schwarz inequality using deterministic weights $\alpha_a := d_a + 1/d > 0$ (where $d_a = \sum_{b,c} W'_{abc}$ is the weight of slice $a$).
  - Simultaneously satisfies $\sum_{a \in A} \alpha_a \le 2$, $\alpha_a \ge d_a$ (capping $\sum_{a} d_a^2 / \alpha_a^2 \le |A| \le d$), and $\alpha_a \ge 1/d$ (capping the inverse weight in the operator-norm terms).
  - **Eliminates:** All $J$ dyadic mode-$A$ degree buckets $A_j$ and the final union/sum over $j$.
  - **Gains:** Shaves a full factor of $k \log d$.

### 2.3 Exact Diagonal Preconditioning $W_1, W_2$ (Eliminating Row/Column Variance Bucketing)
- **What `SOLUTION.md` did:** Partitioned $\mathcal{I}_B$ and $\mathcal{I}_C$ into $P, Q = \lceil (4r+1)\log_2 d \rceil = \Theta(k \log d)$ dyadic variance buckets $R_p, C_q$, proved Markov cardinality bounds $|R_p| \le 8 d^{2r} / 2^p$, applied Schur-complement SoS bounds to each $(p, q)$ block, bounded $\mathbb{E}[\|N_{R_p, C_q}\|_{\mathrm{op}}]$ via Matrix Bernstein, and evaluated the double sum $\sum_{p,q} 2^{-\min(p,q)/2} = O(k \log d)$—losing a factor of $\sqrt{k \log d}$ in the variance term and adding ~1.5 pages of bucketing bookkeeping.
- **What `paper.tex` does (Lemma 3.1, Part C):** Defines two deterministic positive diagonal matrices $W_1 := \mathrm{diag}(V_1(b,b') + d^{1-2r})$ and $W_2 := \mathrm{diag}(V_2(c,c') + d^{1-2r})$ directly from the row/column variance profiles $V_1, V_2$, and preconditions $N_{\mathrm{off}}$ once as $\widetilde{N} := W_1^{-1/2} N_{\mathrm{off}} W_2^{-1/2}$.
  - A **single** degree-$4r$ SoS congruence inequality gives $Q_4 \le \|\widetilde{N}\|_{\mathrm{op}}(\mathrm{tr}(W_1) + \mathrm{tr}(W_2)) \le 4 d \|\widetilde{N}\|_{\mathrm{op}}$ (handling overlapping $r$-tuples via reduced square-free monomials $m_{b,b'}(y) = \prod_{i \in b \oplus b'} y_i$ of degree $\le 2r$).
  - Because $W_2 \succeq d^{1-2r} I$, the exact diagonal variance of $\sum_a \mathbb{E}[\widetilde{B}^{(a)}(\widetilde{B}^{(a)})^\top]$ is uniformly bounded by $\frac{V_1(b_1, b_2)}{(V_1(b_1, b_2) + \Lambda_0)\Lambda_0} \le \Lambda_0^{-1} = d^{2r-1}$ in two lines.
  - **Eliminates:** All row/column buckets $R_p, C_q$, Markov bounds, and the double sum over $(p, q)$.

### 2.4 Matrix Gaussian Series Truncation (Eliminating the Two-Case Threshold and Extra $\ln(2 d^r)$)
- **What `SOLUTION.md` did:** Bounded $\|A^{(a)}\|_{\mathrm{op}}$ via Rademacher Matrix Bernstein with $R_0 = \sqrt{40 D \ln(2d^r)} + 20 \ln(2 d^r)$, required a two-case tail proof ($D \ge R_0/3$ vs. $D < R_0/3$), and bounded $2 R_0^2 \le 1400 D \ln^2(2 d^r)$—incurring an extra $\ln(2 d^r) = \Theta(k \log d)$ factor in the Matrix Bernstein norm parameter (yielding $\log^3 d$ inside $Q_4$).
- **What `paper.tex` does (Lemma 3.1, Part C(3)):** Because $A^{(a)} = \sum_{b,c} g_{abc}(\sqrt{W'_{abc}} e_b e_c^\top)$ is a rectangular **Matrix Gaussian Series**, Tropp's inequality (Theorem 4.6.1) gives a pure sub-Gaussian tail with **no linear Bernstein term**:
  $$\Pr[\|A^{(a)}\|_{\mathrm{op}} > R_0] \le (2 d^r) \exp\!\left(-\frac{R_0^2}{2 D}\right) = (2 d^r)^{-11} \qquad \text{for } R_0 := \sqrt{24 D \ln(2 d^r)}.$$
  - Consequently $2 R_0^2 = 48 D \ln(2 d^r)$ (instead of $1400 D \ln^2(2 d^r)$), shaving a full factor of $k \log d$ inside $\mathbb{E}[Q_4]$ (hence $\sqrt{k \log d}$ after taking the square root!).
  - The truncation remainder is controlled cleanly in one line via Cauchy–Schwarz and the exact fourth moment $\mathbb{E}[\|A^{(a)}\|_F^4] \le 3 d_a^2 \le 3 \alpha_a^2$ (giving $< 1$ error for all $r \ge 1$, avoiding any premature $d^{-6}$ weakening).
  - Similarly, in $Q_2$ and $Q_3$, $\|u_{ab}\|_2$ is truncated in two lines via Borell–TIS Lipschitz concentration (since $g \mapsto \|u_{ab}(g)\|_2$ is $\sqrt{D}$-Lipschitz).

### 2.5 Decoupling + Jensen Sharpening ($e^k \to e^{k/2}$ and Unifying Simple/Multi-Hypergraph $k$-XOR)
- **What `SOLUTION.md` did:** Moved $\sup_Y$ inside random $k$-partite decoupling with full factor $k^k/k! \le e^k$, losing $e^k$ in Theorem 3(1) and $e^{2k}$ in multi-hypergraph $k$-XOR refutation (requiring a separate simple-hypergraph proof to get $e^k$).
- **What `paper.tex` does (Section 3, Proof of Theorem 1.1 & 1.4(1)):** Conditioned on the random partition $S = (S_1, \dots, S_k)$, rescales the captured weights by $W_s(S) := \sum_{U \in S_1 \times \dots \times S_s} W_U$ (which satisfies $\mathbb{E}_S[W_s(S)] \le p_s := s!/s^s > e^{-s}$), pulls out $\sqrt{W_s(S)}$, and applies Jensen's inequality $\frac{1}{p_s}\mathbb{E}_S[\sqrt{W_s(S)}] \le \frac{1}{\sqrt{p_s}} < e^{s/2}$ (using the one-line Taylor bound $e^s > s^s / s!$ with no Stirling approximation).
  - **Gains:** Shaves $e^k \to e^{k/2}$ in weighted SoS width (and $e^{2k} \to e^k$ in semi-random odd $k$-XOR), and gives a single 4-line Rademacher-to-Gaussian proof of Corollary 1.2 and Theorem 1.4(2) that applies simultaneously to simple hypergraphs and arbitrary multi-hypergraphs.

### 2.6 zCDP Privacy Accounting & Direct Quadratic Markov Loss Bound (Section 4)
- **What `SOLUTION.md` did:** Used $(\varepsilon, \delta)$ DRV10 Advanced Composition separately for $S \cdot T$ exponential-mechanism draws and $T$ Gaussian releases (requiring $\varepsilon_{\mathrm{base}}, \delta_{\mathrm{base}} = \delta/(4T)$, verifying $\varepsilon_{\mathrm{draw}} < 1/2$ and $\varepsilon_{\mathrm{base}} < 1$, and carrying the extra factor $L_{\delta, k} = \sqrt{\log(1/\delta)\log((k\log d)/\delta)}$). In the accuracy step, it used Jensen's inequality to drop from weighted $\ell_2$ to weighted $\ell_1$, requiring $\|\hat{T}^{(t)} - \mu(D)\|_{\widehat{W}^{(t)}}^2 \le \alpha^2/1024$.
- **What `paper.tex` does (Section 4):**
  1. **zCDP composition (Bun–Steinke 2016):** Accounts for all $S \cdot T$ query draws ($\frac{1}{2}\varepsilon_{\mathrm{draw}}^2$-zCDP each) and all $T$ weighted Gaussian releases ($\frac{2}{\sigma_0^2 n^2}$-zCDP each) additively in $\rho_{\mathrm{tot}}$-zCDP, then converts once to $(\varepsilon, \delta)$-DP.
     - Cuts $\sigma_0$ from $\Theta\!\bigl(\frac{\sqrt{T} L_{\delta,k}}{\varepsilon n}\bigr)$ to $\frac{8 \sqrt{T \ln(1/\delta)}}{\varepsilon n}$, **eliminating $\sqrt{\log((k\log d)/\delta)}$** (upgrading the overall $\delta$-dependence of Theorems 2 and 3(3) from $\log(1/\delta)$ to $\sqrt{\log(1/\delta)}$), extending validity to all $\delta \in (0, 1/2)$, and cutting the privacy proof to a single clean paragraph.
  2. **Direct quadratic Markov bound:** Uses the pointwise inequality $\ell_U^{(t)}(D) \le \mathbf{1}[|\hat{T}_U^{(t)} - \mu_U(D)| > \alpha/2] \le \frac{4}{\alpha^2}(\hat{T}_U^{(t)} - \mu_U(D))^2$, relaxing the required empirical squared error from $\alpha^2/1024$ to $\alpha^2/32$ (and SDP accuracy from $\alpha^2/10^4$ to $\alpha^2/100$) while shortening the accuracy proof.

---

## 3. Manuscript Cleanliness & Verification Checklist

- **Self-contained STOC/FOCS style:** Clean abstract, introduction with comparison table, preliminaries, unified core proof with explicit constants, framed Algorithm $\mathcal{A}_k$, barrier discussion, and complete 20-entry bibliography.
- **Zero internal meta-commentary:** Removed all draft/audit scaffolding ("Verdict", "Before vs. After", `verify.py` references, referee response notes).
- **Build verification:** `/opt/homebrew/bin/tectonic paper.tex` exited with code `0`, zero warnings, producing `paper.pdf` (19 pages, 238 KiB).
- **File hygiene:** Only `paper.tex`, `paper.pdf`, and `SIMPLIFICATION_NOTES.md` were created inside `prob-01/`; `SOLUTION.md` and `REVISION_NOTES.md` were untouched.
