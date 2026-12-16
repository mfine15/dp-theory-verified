# Point-by-Point Revision Notes: Open Problem #4

We thank the referee for a thorough, sharp, and constructive review ([`REFEREE_FABLE.md`](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-04/REFEREE_FABLE.md)). We have revised [`SOLUTION.md`](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-04/SOLUTION.md) and [`verify.py`](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-04/verify.py) in place to center our genuinely novel contribution (**Theorems 1a–1b** and the properly scoped **Corollary 1**), fix every technical gap and overclaim, update the December 2026 literature landscape, and properly attribute the structural exponential mechanism to Moran–Yan (`arXiv:2610.23160`).

---

## Point-by-Point Response to Required Changes

### 1. Lemma 1 (Conflict Direction), Graph Naming, and Theorem 1a/Corollary 1 Fixes *(Referee §2, §3.1, §7.1)*
- **Fixed Lemma 1:** Corrected the reversed second sentence to the sharp bidirectional characterization
  $$\Delta(D_1, c_1; D_2, c_2) > 2\alpha \;\Longrightarrow\; \alpha\text{-conflict} \;\Longrightarrow\; \Delta(D_1, c_1; D_2, c_2) > \alpha,$$
  proving both directions explicitly (the second via the pointwise minimizer $h^*$ having $\max(\mathrm{err}_1, \mathrm{err}_2) \le \Delta$) and adding the 2-point sharpness example ($\alpha = 1/5$, $\Delta = 3/10 \in (\alpha, 2\alpha]$).
- **Fixed graph naming:** Separated the $\alpha$-conflict graph $G_\alpha(\mathcal{C})$ from the $\gamma$-overlap graph $H_\gamma(\mathcal{C})$ (dropping the misleading `$G_{\gamma/2}$` notation), noting $\omega(G_\alpha(\mathcal{C})) \le \omega(H_\alpha(\mathcal{C}))$.
- **Fixed Theorem 1a cosmetic $\gamma \to 1$ edge case:** Replaced $\exp(O((v/\gamma)\log(1/\gamma)))$ with $\exp(O((v/\gamma)\log(e/\gamma)))$ and explicitly stated $M \le 1$ when $v = 0$.
- **Updated Corollary 1:** Now invokes Lemma 1 ($\alpha$-conflict $\Rightarrow \Delta > \alpha$) and Theorem 1a with **$\gamma = \alpha$** (instead of $2\alpha$), giving $\mathcal{M}(\mathcal{P}, 2r) \le \exp(O((v/\alpha)\log(e/\alpha)))$.

### 2. Removal of False $\chi(G_\alpha)$ Coloring Claims *(Referee §3.2, §7.2)*
- **Deleted all false $\chi(G_\alpha)$-cover claims** from §2, §3, and §5 (specifically removing the claim that an $M$-coloring yields an $M$-hypothesis $\alpha$-cover and that strong lower bounds require $\chi(G_\alpha) \ge 2^{\Omega(n)}$).
- Added an explicit explanation of why pairwise compatibility lacks a Helly property, including both the 3-point example ($\mathcal{X} = [3], \alpha = 1/3$, $\{000, 110, 101, 011\}$) and the unbounded-gap VC-2 example on $\mathbb{F}_q^2$ ($\chi(G_\alpha) = 1$ yet cover number $\Omega(q)$).
- Replaced $\chi(G_\alpha)$ with the standard output-only quantities: **cover number / representation dimension** (Beimel–Nissim–Stemmer 2013) and **fractional clique number** (**Alon–Moran–Schefler–Yehudayoff, COLT 2024, `arXiv:2304.03996`**).

### 3. Scoping Corollary 1 to Unique-Decoding / Integral Packing Reductions *(Referee §3.3, §7.3)*
- Narrowed Corollary 1's claims strictly to **unique-decoding (integral packing)** reductions, and clarified that it directly bounds $\log \mathcal{M}(\mathcal{P}, 2r)$ rather than sample complexity without privacy parameters $(\varepsilon, \delta)$ (noting the $v$-cube $\Omega(v/(\alpha\varepsilon))$ example when $\varepsilon \ll 1/\log(e/\alpha)$).
- Deleted the false claim that strong lower bounds *must* avoid output-only decoding and trace sample-level correlations.
- Added an explicit discussion of output-only lower bounds that **bypass** Corollary 1, including:
  - **Lines over $\mathbb{F}_p^2$ ($d_{\mathrm{VC}} = 2$):** fractional/measure packing yielding $\Omega(\log p / \varepsilon)$ pure DP and $\Omega(\min\{\log p, \log(\varepsilon/\delta)\}/\varepsilon)$ approximate DP (Feldman–Xiao / Beimel et al. / **Dharangutte–Sanyal, `arXiv:2610.41980`**).
  - **Weak decoders** ($1/4 < r < 1/2$ on $\{0, 1\}^d$, where Plotkin gives $\mathcal{M}(\mathcal{P}, 2r) = O(1)$ while radius-$r$ balls have measure $2^{-\Omega(d)}$).
  - The contrast between integral and fractional clique numbers (**Alon–Moran–Schefler–Yehudayoff, COLT 2024**).

### 4. Updated December 2026 Literature Landscape & Frontier *(Referee §5.1, §7.4)*
- Rewrote §1 and §5 around **Stemmer–Tsfadia (`arXiv:2611.39890`, Theorem 1.1)**, which proves $\Omega(d_L \log d_L)$ at $d_{\mathrm{VC}} \le 2$ (matching **Moran–Yan `arXiv:2610.23160`**'s $O(d_L \log d_L)$).
- Corrected all outdated frontier claims:
  - Worst-case $d_L$-dependence is **settled at $\Theta(d_L \log d_L)$**, even at $d_{\mathrm{VC}} \le 2$.
  - Removing $\log d_L$ in general is settled **negatively**; reaching $\Omega(d_L)$ (and $\Omega(d_L \log d_L)$) at $d_{\mathrm{VC}} = 2$ is settled **affirmatively**.
  - Reframed NST (COLT 2026) Open Question 2 accurately around **$\log |\mathcal{C}|$** at constant VC dimension: the remaining open exponential gap at $d_{\mathrm{VC}} = 2$ is $\Omega(\log\log\log |\mathcal{C}|)$ (Stemmer–Tsfadia Theorem 1.2) vs. $O(\log |\mathcal{C}|)$.
- Added missing citations: **Dharangutte–Sanyal (`arXiv:2610.41980`)** and **Alon–Moran–Schefler–Yehudayoff (COLT 2024, `arXiv:2304.03996`)**, and cited **Yan (`arXiv:2505.06581`)** without the unverified `NeurIPS'25` venue label.

### 5. Proper Attribution to Moran–Yan & Framing of Theorems 2–3 *(Referee §5.2, §7.5)*
- Explicitly attributed the Structural Exponential Mechanism (weights, rank penalty, parent map, preimage multiplicity, unconditional privacy) and the proper subspace result to **Moran–Yan (`arXiv:2610.23160`, Theorems 2 & 3)**.
- Reframed §4 clearly as an extension of Moran–Yan, claiming only our concrete additions: (i) one-sided error stability (essential for $k$-unions where positives-only scoring fails due to mixed-flat false positives), (ii) direct substitution-DP constants for all $\varepsilon > 0$ and $\delta \in (0, 1)$, (iii) general rank-capped matroid flats, and (iv) unions of $k$ matroid flats of rank $\le d$.
- Removed the unsupported `"Optimal"` label for general matroids in Theorem 3, instead noting tightness for subspaces over large $\mathbb{F}_p$ via Dharangutte–Sanyal (`arXiv:2610.41980`), and added the caveat that $\log(1/\delta)$ already exceeds $\log d$ in the standard $\delta \ll 1/n$ regime.

### 6. Technical Repairs to Theorems 2 & 3 *(Referee §1, §4.2–§4.4, §7.6)*
- **Theorem 2 utility constants:** Assumed $R \ge 1$, replaced $\Delta$ by $\max(\Delta, 1)$ (accounting for $\ln(e^\varepsilon + 1) \le \varepsilon + \ln 2$ at large $\varepsilon$ and $\Delta = 0$) and $\log(A/(\alpha\varepsilon))$ by $\log(2 + A/(\alpha\varepsilon))$ (plus $\log(2B/\delta)$), and stated the sample bound in terms of $n_{\mathrm{UC}}(\mathcal{H}; \alpha, \beta/2)$ via a self-contained growth-function uniform convergence lemma (**Lemma 2**).
- **Theorem 3.1 rank cap & affine flats:** Restated Theorem 3 for **flats of rank $\le d$ in an arbitrary (possibly infinite-rank) matroid** with $\mathcal{K}_1(S) = \{\mathrm{cl}(A) : A \subseteq S^+, \mathrm{rank}(A) \le d\}$ (preserving parent closure and properness with zero ambient-dimension dependence). Explicitly distinguished linear subspaces of dim $\le d$ (rank $\le d$ in the vector matroid) from affine subspaces of dim $\le d$ (rank $\le d + 1$ in the affine matroid). Added a one-sentence explicit note on duplicate $(x, 1)$ records in Steinitz exchange.
- **$\varepsilon \in (0, 1]$ hypothesis:** Explicitly required $\varepsilon \in (0, 1]$ for the simplified sample bounds in Theorem 3 (noting unconditional privacy holds for all $\varepsilon > 0$ and general $\varepsilon > 0$ retains the additive non-private term).
- **Theorem 3.2 growth-function repair:** Eliminated the $\log k \cdot \log(1/\alpha)$ gap by applying **Lemma 2** directly with $\Pi_{\mathcal{F}_{k, \le d}}(2n) \le (\Pi_{\mathcal{F}_{\le d}}(2n))^k \le (2en/d)^{kd}$, yielding $n_{\mathrm{UC}} = O((kd \log(2k/\alpha) + \log(2/\beta))/\alpha)$ and closing the proof of Theorem 3.2 completely.

### 7. Updates to `verify.py` *(Referee §6, §7.7)*
- **Aligned $\varepsilon' = \varepsilon / 2$** everywhere in `verify.py` (replacing the earlier $\varepsilon/3$), testing exact add/remove divergence at $\varepsilon' = \varepsilon/2$ and substitution divergence at $\varepsilon = 2\varepsilon'$.
- **Expanded and accurately labeled DP audit:** Replaced the `"Exhaustive"` label with `"Randomized & Adversarial Non-Realizable Hockey-Stick DP Audit"`, explicitly verifying and reporting non-realizability counts (579/700 strictly non-realizable pairs, plus deterministic contradictory-label, duplicate, and self-loop tests) across:
  - Linear subspaces ($k = 1, 2$) at $(\varepsilon, \delta) \in \{(1.0, 0.05), (0.3, 0.20), (3.0, 0.50), (1.0, 0.90)\}$,
  - Affine subspaces ($\dim \le 1$, rank $\le 2$ in the affine matroid on $\mathbb{F}_2^4$),
  - A graphic matroid with a self-loop and parallel edges (rank $\le 2$).
- **Added Theorem 1a one-step peeling recursion test:** Verified invariants (I1) and (I2) across 1,500 random instances (13,427 surviving pairs; worst I1 slack `3.041e-02`, worst I2 slack `0.000e+00`).
- **Added Lemma 1 & $\chi(G_\alpha)$ counterexample checks:** Verified the 2-point sharpness example, Lemma 1's exact identity and bidirectional implications across 2,000 random trials, and the 3-point $\chi(G_{1/3}) = 1$ non-coverable counterexample.
- **Added empirical PAC utility test for $k = 2$ ($d = 2$):** Verified Theorem 3.2 with hard cross-sum negatives (inducing mixed-flat false positives) across $D \in \{4, 8, 12, 16\}$ at fixed $n = 600$ alongside Theorem 3.1 ($k = 1, d = 2, n = 240$), achieving `mean true err = 0.00000` and `Pr[err <= 0.05] = 1.00` uniformly across all ambient dimensions.
