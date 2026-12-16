# Revision Notes — Batch-2 DP Open Problem #32 (Round 2)

This document provides a point-by-point response to every P0, P1, P2, literature-audit, and verification-suite finding in `REFEREE_FABLE.md` (which has not been modified).

---

## Global Rescoping & Framing

- **Verdict & Claims:** Removed "Solved", "complete, airtight", and "exact" throughout `SOLUTION.md`. Replaced the verdict line with an honest status summary: *"Core Pure-DP Regression & GLM Results Proved; Agnostic PAC Learning Credited to Prior Work; Linear-in-$d$ Approximate-DP GLMs Open."*
- **Structure:** Reorganized `SOLUTION.md` to lead with our genuinely new pure-DP regression and GLM results as **Part 1** (**Theorem 1** [formerly Thm. 2.1], **Lemma 1** [new expectation conversion], **Theorem 2** [formerly Thm. 2.2], **Lemma 2 & Theorem 3** [formerly Lemma 2.4 & Thm. 2.4(1)], and **Theorem 4** [formerly Thm. 2.3]), and moved the agnostic PAC learning material to **Part 2** (**Propositions A.1–A.3**, formerly Thms. 1.1–1.3) explicitly framed as background, attribution, and self-contained exposition.

---

## P0 Findings (All Resolved)

### P0-1. Part 1 attribution to Li–Wang–Ye (ICML 2024 & COLT 2025)
- **Fix:** Explicitly credited **Li–Wang–Ye** (ICML 2024 `arXiv:2407.20640`, Thm. 3.4) for establishing $\widetilde{\Theta}(\mathrm{PRDim}(\mathcal{C})/(\alpha\varepsilon) + \mathrm{VC}(\mathcal{C})/\alpha^2)$ (decoupling $\mathrm{PRDim}$ from $1/\alpha^2$), and **Li–Wang–Ye** (COLT 2025 `arXiv:2510.01291`, Thm. 3.6) for their general realizable-to-agnostic reduction whose $\delta = 0$ instantiation with Beimel–Nissim–Stemmer yields $\mathrm{VC}/\alpha^2$ without $\log(1/\alpha)$, strictly dominating our Proposition A.1.
- **Positioning:** Repositioned Proposition A.1 strictly as a short, self-contained, one-shot Radon–Nikodym mechanism with an elementary exact pure-DP proof, not a new sample-complexity theorem.

### P0-2. Theorem 1.3 attribution to Feldman–Xiao (COLT 2014)
- **Fix:** Added full citation and explicit credit to **Feldman–Xiao** (COLT 2014 `arXiv:1402.6278`, Thms. 1.3 & 5.3 / §5–§6, with credit to Aaronson 2004 and Zhang 2011) for introducing $\mathrm{LINE}_p$, proving $\mathrm{LDim}(\mathrm{LINE}_p)=2$, $\mathrm{PRDim}(\mathrm{LINE}_p)=\Theta(\log p)$, and giving a $p$-independent $(\varepsilon,\delta)$-DP learner; also cited **Dharangutte–Sanyal** (`arXiv:2610.41980`). Presented our incidence calculation strictly as a short second-moment reproof, alongside the newly proved $\mathrm{PRDim}(\mathrm{LINE}_{\mathbb{Q}}) = \infty$ (Proposition A.3).

### P0-3. Broken §2.4 PTR mechanism & unsupported linear-in-$d$ approximate-DP GLM claim
- **Fix:** Deleted Section 2.4 completely and withdrew the unsupported second bullet of old Theorem 2.4(2) (linear-in-$d$ $\kappa$-free approximate-DP logistic regression) from the executive summary, theorem statement, and summary table.
- **Explicit status:** Stated transparently in Section 1.4 and the Summary Table what is known for approximate-DP GLMs (Brown–Hopkins–Smith COLT 2023 `arXiv:2301.12250` preconditioning + Cai–Wang–Zhang `arXiv:2011.03900` gives $\kappa$-free $\widetilde{O}(d^2\mathrm{polylog}(1/\delta)/\varepsilon)$) vs. what remains open (linear-in-$d$, $\kappa$-free $(\varepsilon,\delta)$-DP GLMs), noting why naive max-leverage PTR fails ($d_{\mathrm{stab}}(S) \le 1$, also demonstrated in `verify.py` Test 4).

### P0-4. Approximate-DP linear regression rates & missing $\log(1/\delta)/\varepsilon$ lower bound
- **Fix:** Replaced the misattributed unified rate in Theorem 2(2) (formerly Thm. 2.2(2)) and the Summary Table with the exact published rates of all three papers:
  - **HPTR (Liu–Kong–Oh, `arXiv:2111.06578`, Cor. 4.16):** $\widetilde{O}(d/\alpha^2 + (d+\log(1/\delta))/(\alpha\varepsilon))$ (exponential time, up to $\log(1/\alpha)$);
  - **Brown et al. (COLT 2024 `arXiv:2404.15409`, Thm. 5):** $\widetilde{O}(d/\alpha^2 + d\sqrt{\log(1/\delta)}/(\alpha\varepsilon) + d\log^2(1/\delta)/\varepsilon^2)$ (poly-time);
  - **Anderson et al. (STOC 2025 `arXiv:2503.24321`, Thm. E.5):** $\widetilde{O}(d^2/\alpha^2 + d/(\alpha\varepsilon) + (d+\log(1/\delta))/\varepsilon)$ (poly-time, Gaussian, noting the $d^2/\alpha^2$ term and statistical-query barrier).
- **Lower bound:** Added a complete 6-line proof in Theorem 2(2) of $n \ge \frac{\ln(1 + 3\varepsilon/(4\delta))}{\varepsilon} = \Omega(\frac{\log(\varepsilon/\delta)}{\varepsilon})$ via $(\varepsilon,\delta)$-DP group privacy against $M \to \infty$ disjoint acceptance sets when $\kappa$ or $\Gamma$ is unbounded ($\delta \le \varepsilon/4$).

### P0-5. False $\Gamma$-dependence in Theorem 2.2(3)
- **Fix:** Corrected Theorem 2(3) (formerly Thm. 2.2(3)) and the Executive Summary to the exact three-regime picture:
  1. **Trivial regime ($n \le c_1 d\log\kappa/\varepsilon$):** $\mathcal{R}_{\mathrm{pred}}^{\mathrm{pure}} = \Theta(\Gamma^2\sigma^2)$ (no $\Gamma$ in the trivial-risk threshold, since $\Gamma$ cancels at packing radius $r = \Gamma\sigma/4$).
  2. **Exponential-decay regime ($C_1(d + d\log(2\sqrt{\kappa})/\varepsilon) \le n \le c_2 d\log(\Gamma\sqrt{\kappa})/\varepsilon$):** matching $\Omega(\Gamma^2\kappa\sigma^2 e^{-2n\varepsilon/(d-1)})$ lower bound (packing at general $r \in [\sigma, \Gamma\sigma/4]$) and $O(\Gamma^2\kappa\sigma^2 e^{-2c_0 n\varepsilon/d})$ upper bound (via Theorem 1(1) with inflated noise $\sigma' = \Gamma\sigma/\Gamma'$ and $\beta = 1/(25(\Gamma')^2\kappa)$).
  3. **Fine regime ($n \ge C_2(d + d\log((\Gamma+1)\sqrt{\kappa})/\varepsilon)$):** $\widetilde{\Theta}_K(\sigma^2(d/n + d^2/(n^2\varepsilon^2)))$ via Lemma 1.
- **Regression check:** Added to `verify.py` Test 2e, verifying both the counterexample to the old $\Gamma$-threshold and the seamless matching at both regime endpoints.

---

## P1 Findings (All Resolved)

### P1-1. Missing $d\log(1/\alpha)/(\alpha\varepsilon)$ branch in Part C of Thm. 1.1 (now Prop. A.1)
- **Fix:** Added **Lemma A.1** proving $d = \mathrm{VC}(\mathcal{C}) \le 8(\mathrm{PRDim}(\mathcal{C}) + 1)$ via the binary-entropy Hamming ball bound $\sum_{j=0}^{\lfloor d/4\rfloor}\binom{d}{j} \le 2^{H_2(1/4)d}$ ($r \ge 0.1308\,d - 0.2877$). Explicitly bounded **both** the $\frac{1}{\alpha^2}$ and $\frac{1}{\alpha\varepsilon}$ branches of $\frac{1}{\alpha\varepsilon_2}$, absorbing $\frac{d(\ln(e/\alpha)+1)}{\alpha\varepsilon}$ into $O(\frac{(r+1)\log(1/\alpha)}{\alpha\varepsilon})$.
- **Regression check:** Verified Lemma A.1 and the full `d/(alpha*eps2) * ln(e*max(M,d)/d)` bound across 5000 tuples (including $\varepsilon \ll \alpha$) in `verify.py` Test 6c.

### P1-2. Non-instance in Thm. 1.2 item 2 (now Prop. A.2)
- **Fix:** Replaced the broken $(1-4\alpha)\delta_{(x_0, c_0)} + 4\alpha\delta_{(x_0, c_1)}$ distribution with $\mathcal{D}_0 = \delta_{x_0}\otimes\mathrm{Bern}(\frac{1}{2}-2\alpha)$ vs. $\mathcal{D}_1 = \delta_{x_0}\otimes\mathrm{Bern}(\frac{1}{2}+2\alpha)$, which have distinct optima, excess error $4\alpha > \alpha$, and $\mathrm{TV} = 4\alpha$. Verified in `verify.py` Test 6d.

### P1-3. Replacement-adjacency privacy bug in Thm. 1.3 Step 1 (now Prop. A.3)
- **Fix:** Changed Step 1 to add **independent** $\mathrm{Lap}(4/\varepsilon)$ noise to each active bin $c(x) \ge 1$ against a **fixed** threshold $\tau_1 = \frac{4\ln(4/\delta)}{\varepsilon} + 1$. Under replacement of one example, at most two coordinates change by $\pm 1$, each is $(\varepsilon/4, \delta/8)$-DP, so basic composition gives $(\varepsilon/2, \delta/4)$-DP $\subseteq (\varepsilon/2, \delta/2)$-DP. Also added $+2$ to Step 2's threshold ($\tau_2 = \frac{4\ln(4/\delta)}{\varepsilon} + 2$) so boundary release probability is $\delta/8$ for all $\varepsilon > 0$.
- **Regression check:** Verified in `verify.py` Test 7b that the old $\mathrm{Lap}(2/\varepsilon)$ violates $(\varepsilon/2,\delta/2)$-DP (exact log-ratio $1.0000$ at $\varepsilon=1$), while the fixed Step 1 passes all 16 subset events on both straddling and $(1,0)$ vs. $(0,1)$ boundary pairs.

### P1-4. Unproved $\mathrm{PRDim}(\mathrm{LINE}_{\mathbb{Q}}) = \infty$ (now Prop. A.3)
- **Fix:** Replaced the broken grid sketch with a complete, elementary proof using $Q = \mathrm{lcm}(1, \dots, k)$, $D_{a,b} = \frac{1}{2}\mathrm{Unif}\{(x, ax+b)\} + \frac{1}{2}\mathrm{Unif}\{(x, ax+b+Q)\}$, Parseval in $b \in \mathbb{Z}$, Dirichlet's approximation theorem, and Schur's test on $E(\xi)^* E(\xi)$ (proving $\frac{M(h)}{N^3} \le \frac{180}{k}$ and hence $\mathrm{PRDim}(\mathrm{LINE}_{\mathbb{Q}}) \ge \ln(k/240) \to \infty$); also noted the 2-line alternative for $\overline{\mathbb{F}}_p$.
- **Regression check:** Verified the Parseval identity to $< 10^{-6}$ relative error and the Dirichlet/Schur spectral upper bound for $k = 2, 3, 4$ in `verify.py` Test 7c.

### P1-5. Broken $d = 1$ single-stage grid upper bound in Thm. 2.1(3) (now Thm. 1(3))
- **Fix:** Replaced the single-stage geometric grid with a rigorous **two-stage pure $\varepsilon$-DP mechanism** on disjoint halves $S_1, S_2$:
  - **Stage 1 ($S_1$):** Estimates $\hat\Sigma_1 \in \mathcal{G}_\Sigma = \{2^{-j} : 0 \le j \le \lceil\log_2\kappa\rceil\}$ to within $[\frac{1}{16}\Sigma, 8\Sigma]$ via a sensitivity-1 resilience score, requiring only $O_K(\frac{\log\log(\kappa+2)+\log(1/\beta)}{\varepsilon})$ samples (decoupled from $1/\alpha$!).
  - **Stage 2 ($S_2$):** Runs the continuous $d=1$ Lebesgue-measure concentric-shell mechanism on $[-2R_1, 2R_1]$ with $R_1 = \frac{4(\Gamma+1)\sigma}{\sqrt{\hat\Sigma_1}}$, where $\sqrt{\Sigma/\hat\Sigma_1} \le 4$ cancels $\kappa$ completely from the outer-shell ratio $\frac{\mathrm{Vol}(B_{\mathrm{out}})}{\mathrm{Vol}(G)} \le \frac{128(\Gamma+1)}{\alpha}$.
- **Regression check:** `verify.py` Test 3 reproduces the old grid's $\Theta(\log\kappa)$ failure ratios (`[1981, 2902, 4744, 8429]`) and verifies the new two-stage mechanism up to $\kappa = 10^{32}$.

### P1-6. Block sample-threshold violation & sample reuse in Thm. 2.3 (now Thm. 4)
- **Fix:**
  1. **Sample splitting:** Split $S$ into disjoint halves $S_1, S_2$ so $\hat\theta_1$ (and hence $\delta^*$) is independent of $S_2$, restoring independence of block covariates and residuals and giving exact pure $\varepsilon$-DP by parallel composition.
  2. **Data-independent threshold fallback:** For each active block $B_m$ ($L = \lceil\log_2(2d)\rceil$), whenever $n_2 < C_0(d_m + d_m/\varepsilon_m)$ we skip Stage 2 and keep the Stage-1 estimate ($\hat\delta_{B_m} = 0$). In that regime $2^{-m} < \frac{8C_0 S_{\mathrm{act}}}{n\varepsilon}$, so the deterministic fallback error on $E_1$ is at most $(2^{-m}a_{\max})^2\sigma^2 \le \frac{256 C_0^2 (\mathrm{tr}(\Sigma^{-1/2}))^2\sigma^2}{n^2\varepsilon^2}$.
- **Regression check:** `verify.py` Test 5 tests Fable's exact adversarial two-block spectrum, confirming unconditional Stage 2 violates $n_2 \ge C_0 d_m/\varepsilon_m$ by $> 5\times$, while the threshold-fallback rule satisfies every block threshold and target risk bound.

### P1-7. Narrowed novelty claims & $\kappa$ interpretation
- **Fix:** Explicitly credited **Asi–Ullman–Zakynthinou** (`2302.01855`) for linear-in-$d$ pure-DP regression, **Anderson et al.** (`2503.24321`, Thm. 5.1) for decoupling $d\log(R\sqrt{L})/\varepsilon$, **Hopkins et al.** (`2212.05015`) for the volume-ratio framework, and **HPTR** (`2111.06578`) for resilience conditions. Explicitly interpreted $\log((\Gamma+1)\sqrt{\kappa})$ as the log Euclidean prior radius (referencing Theorem 2(1)) rather than an intrinsic cost of ill-conditioning.

---

## P2 Findings & Literature Audit (All Resolved)

1. **P2-1 (Constant slip `4` $\to$ `4.063`):** Corrected Theorem 1(1) to explicitly record $\frac{4\sqrt{2}}{3}(1+\frac{2}{\sqrt{3}}) \approx 4.063 < 5$, using $5 C_0$, $r_{\min} = 20 C_0\alpha$, $r_0 = 10 C_0\eta_0\ln(e/\eta_0)$, and inner-shell ratio $(160 C_0 \cdot 2^j)^d$ (verified in `verify.py` Test 1a–1b).
2. **P2-2 (Parameter ranges):** Consistently restricted lower bounds to $\alpha \in (0, 1/8)$, $\beta \in (0, 1/4)$, $\varepsilon \in (0, 1]$ everywhere (Executive Summary, Theorem 1, Proposition A.2).
3. **P2-3 (Direct-sum remark):** Removed unproved claims for $\mathcal{C}_{d,p}$, cited **Dharangutte–Sanyal** (`arXiv:2610.41980`), and corrected the approximate-DP scaling to $d\cdot\min(\log p, \log(1/\delta))/(\alpha\varepsilon)$.
4. **P2-4 (Truncated inner shells in Thm. 2(1)):** Proved the convexity volume inequality $\mathrm{Vol}((\theta^* + \lambda(G-\theta^*)) \cap K) \le \lambda^d\mathrm{Vol}(G \cap K)$ for convex $K \ni \theta^*$ (verified numerically in `verify.py` Test 2c) and verified soundness for rank-deficient $\Sigma$ via $\hat\Sigma^{\dagger/2}$.
5. **P2-5 (High probability to expectation):** Added standalone **Lemma 1** (3-way sample split + pure-DP 1D distance gating on $S_3$) converting Theorem 1(1) into expected squared prediction risk without leaking $\log\kappa$, $\log\Gamma$, or $\log(1/\varepsilon)$ into the post-threshold rate, and wrote out explicit expectation bounds for both Theorem 2(3) and Theorem 4.
6. **P2-6 (Approximate-DP lower bound in Thm. 4):** Wrote out the complete diagonal-$\Sigma$ score-attack / Stein-lemma lower bound using the cosine prior $\pi(t) = \frac{1}{r}\cos^2(\frac{\pi t}{2r})$ ($I(\pi) = \pi^2/r^2$, verified in `verify.py` Test 5b), explicit tail truncation $T = 4M_0(k + \sqrt{k}\ln(1/\delta))$, and explicit range $\delta \le \frac{c\varepsilon}{d\log(d/\varepsilon)}$.
7. **P2-7 (Thm. 3 / old Thm. 2.4 scope & heading):** Explicitly assumed $\phi = \Theta(1)$ and $\alpha \in (0, c_0)$, separated the all-regular-GLM upper bound from the logistic-regression lower bound, replaced "Proof Sketch … (Full Details)" with "Proof of Theorem 3", and wrote out the exact ray-integral bound $\mathcal{R}_{\mathrm{GLM}} \ge \frac{\mu_0}{512 K^4}\min(\|\Delta\|_\Sigma^2, \|\Delta\|_\Sigma)$ (verified in `verify.py` Test 4b).
8. **P2-8 (`verify.py` wording & audit hardening):** Replaced "independently verified" with an honest description of numerical sanity and mutation-sensitive regression tests. Rebuilt `verify.py` so every audit mutation Fable identified now triggers failure:
   - Removing subsampling (`p = 1`) fails Test 6 (`verify.py` asserts both `p = eps/10` passes AND `p = 1` violates $e^\varepsilon$);
   - Cutting shell sample size (`n_inner` or `n_outer`) by $2\times$ fails Test 1c (calibrated non-underflowing sums in $[10^{-6}, \beta/4]$);
   - Large outlier corruptions ($500\sigma$) are tested honestly in Test 1d (demonstrating covariance explosion AND Condition-2 rejection, vs. $[3/4, 4/3]$ stability for Condition-2-resilient neighbors);
   - Removed the broken Fisher-shift test and added explicit tests for P0-3 leverage blow-up, P0-5 noise inflation, P1-1 `m2` branches, P1-2 `Bern` instance, P1-3 Step-1 histogram DP, P1-4 `LINE_Q` Parseval/Dirichlet bounds, P1-5 $d=1$ old grid bug + new 2-stage mechanism, and P1-6 adversarial block thresholds.
9. **Literature audit updates:** Fixed **Brown–Hopkins–Smith** (`2301.12250`) venue to **COLT 2023** (not STOC 2023), and added all required/recommended citations: **Feldman–Xiao** (`1402.6278`), **Liu–Kong–Oh / HPTR** (`2111.06578`), **Asi–Ullman–Zakynthinou** (`2302.01855`), **Dagan, Jordan, Yang, Zakynthinou, and Zhivotovskiy** (`2411.00775`, author list corrected in Round-2 polish), **Moran–Yan** (`2610.23160`, updating the table's $\mathrm{LDim}$ entry), **Dharangutte–Sanyal** (`2610.41980`), **Gaucher et al.** (`2611.06615`), and **d'Orsi et al.** (`2612.11336`).

---

## Round-2 Polish Summary (Response to `REFEREE_FABLE_R2.md`)

All 3 P1 items, all 12 P2 items, and the `verify.py` hardening requests from `REFEREE_FABLE_R2.md` (which has not been modified) are resolved below. Line references (`L…`) refer to the updated `SOLUTION.md` (465 lines).

### P1 Items (All 3 Resolved)

1. **P1-A (Brown–Hopkins–Smith `2301.12250` spectral-norm rate & CWZ assumptions):**
   - Corrected the spectral-norm preconditioning rate from $d^2$ (their Frobenius-norm rate) to $O(d + \frac{d^{3/2}\sqrt{\log(1/\delta)} + d\log(1/\delta)}{\varepsilon})$ (Thms. 4 & 43, Gaussian data) at `L28`, `L50`, `L298–L305`, `L452`, and `L457`.
   - Presented the approximate-DP GLM bound (`L298–L304`) explicitly as a two-stage composition on disjoint halves with a short proof, restricted to bounded $\|\psi'\|_\infty \le c_1$ (CWZ assumption G1, e.g. logistic regression, explicitly noting G1 excludes Gaussian GLMs) and Gaussian covariates with high-probability norm truncation at $C\sqrt{d\log(n_2/\beta)}$ for CWZ assumption D1.
   - Updated the pure-vs-approximate separation threshold to $\log\kappa \gg \sqrt{d\log(1/\delta)} + \log(1/\delta)$ (`L304`) and updated the Summary Table (`L452`) and Open Frontier 1 (`L457`) to reflect the remaining gap between $d^{3/2}$ and linear-in-$d$.
2. **P1-B (Theorem 4 $(\varepsilon,\delta)$-DP expected-risk sample threshold):**
   - Updated Theorem 4's $(\varepsilon,\delta)$-DP post-threshold regime to $n \ge \widetilde{C}(d + \frac{d + \log(1/\delta) + \log(\Gamma+1)}{\varepsilon})$ (`L31`, `L312`, `L339`), still improving by a factor of $d$ on $\log(\Gamma+1)$ over pure DP's $d\log(\Gamma+1)/\varepsilon$.
   - Explicitly projected the Stage-1 HPTR output onto the known convex SNR ball $B_2(\Gamma\sigma)$ (mapping $\perp \mapsto 0$) at $\alpha_1 = 1/16$ and $\zeta = \beta_1 = \frac{1}{112(\Gamma+1)^2(n\varepsilon)^2}$ (`L338–L340`).
3. **P1-C (`arXiv:2411.00775` authors):**
   - Corrected the author list everywhere to **Dagan, Jordan, Yang, Zakynthinou, and Zhivotovskiy** (`SOLUTION.md` `L31`, `L54`, `L314`, and `REVISION_NOTES.md` `L91`).

### P2 Items (All 12 Resolved)

1. **P2-1 (Theorem 3 completeness constants):** Shrunk the good-ellipsoid radius to $r_G := \frac{c\mu_0\tilde\alpha}{4 L_\psi} = \frac{\tau}{4 L_\psi}$, set $\mathcal{E}_2$ noise tolerance to $\tau/4$, deleted the undefined $\tau', \tilde\alpha_{\mathrm{err}}$ parenthetical, and wrote out the exact Condition 1 bound $\frac{1+\sqrt{3/2}}{4}\tau < 0.56\,\tau < \tau$ and Condition 3 bound (`L275–L280`). Verified in `verify.py` Test 4c (old radius fails 142/300 trials; repaired radius fails 0/300 trials, including with $\tau/4$ noise and for logistic regression).
2. **P2-2 (Theorem 3 general-$(\sigma, L_\psi, \mu_0, \Gamma)$ formula):** Explicitly derived the general-parameter sample complexity in the Proof of Theorem 3 (`L267–L269`, `L275–L292`), using the exact volume ratio $\frac{2R_{\mathrm{eff}}}{r_G} = \frac{8(\Gamma+1)\sqrt{\kappa}\,L_\psi^{3/2}}{c\mu_0\alpha}$ and guarding every logarithm with $e + \cdots$ (or $e L_\psi/\mu_0 \ge e$) so all logarithms are strictly $\ge 1$. Verified on Fable's $V = 10^4$ corner case in `verify.py` Test 4d.
3. **P2-3 (Theorem 2(2) heading and $\delta$ range):** Renamed the heading from "Matching $(\varepsilon,\delta)$-DP lower bound" to "$(\varepsilon,\delta)$-DP group-privacy lower bound in $\log(\varepsilon/\delta)/\varepsilon$" and explicitly stated that the additional $\Omega(d/\alpha^2 + d/(\alpha\varepsilon))$ lower bound applies in the fingerprinting regime $\delta \le c\varepsilon/(d\log(ed/\varepsilon))$ (or $\delta < n^{-1-\omega}$), noting HPTR's $\log(1/\delta)/(\alpha\varepsilon)$ upper bound (`L218`).
4. **P2-4 (Anderson et al. `2503.24321` Theorem C.1):** Cited Theorem C.1 explicitly for the pure-DP lower bound in Theorem 2(1) (at $L = 1$), the $\Gamma$-part of Theorem 1(2), the Literature Audit, and the Summary Table (`L17`, `L56`, `L208`, `L450`).
5. **P2-5 (Theorem 2(3) trivial regime at $d = 2, \kappa = 16$):** Replaced $\mathcal{R}_{\mathrm{pred}}^{\mathrm{pure}}(n) \le r^2/2$ by $\le r^2/8$ so Markov gives success probability $\ge 7/8$ and $\frac{7}{8}M \ge \frac{7}{4} > 1$ is strictly non-vacuous at $d = 2, \kappa = 16$ (`L231`; verified in `verify.py` Test 2e).
6. **P2-6 (Theorem 4 Stage 1):** Changed $\alpha_1 = 1/2$ to $\alpha_1 = 1/16 \in (0, 1/8)$ (`L338–L339`) and explicitly bounded the **combined** estimator error $\|\hat\theta_1 + \hat\delta - \theta^*\|_2^2 \le 2\|\hat\theta_1 - \theta^*\|_2^2 + 2\|\hat\delta\|_2^2 \le 112(\Gamma+1)^2 a_{\max}^2\sigma^2$ on $E_1^c$ using the deterministic Stage-2 block support bounds (`L340`; verified in `verify.py` Test 5c).
7. **P2-7 (Theorem 4 $\delta$ range):** Replaced $\log(d/\varepsilon)$ by $\log(ed/\varepsilon)$ everywhere so the bound is non-vacuous at $d = \varepsilon = 1$ (`L33`, `L218`, `L312`, `L331`; verified in `verify.py` Test 5c).
8. **P2-8 (Proposition A.3 learner):** Specified a data-independent total order $\prec$ on $\mathbb{F}^2$ for selecting the first two released points in Step 1 (`L432–L433`), removed the dangling "identically to before" reference, and wrote out the complete self-contained utility proof across all three cases via the disjoint measurable partition $A, B \subset L^*$ (`L435–L438`).
9. **P2-9 (Gaucher et al. `2611.06615` scope):** Qualified all four citations (`L33`, `L57`, `L314`, `L451`) to state that Gaucher et al. prove unknown-$\Sigma$ impossibility for Gaussian *mean estimation*, suggesting by analogy why known $\Sigma$ is essential for Theorem 4.
10. **P2-10 (Proposition A.2 item 2 corner case):** Explicitly addressed $\beta \in (\frac{1}{2e^2}, \frac{1}{4})$ when $\varepsilon > \ln 2$, showing item 1's $\Omega(1/\alpha^2)$ covers $\varepsilon \ge \alpha$ while $\ln(1/(2\beta)) - \varepsilon > 1/2$ for $\varepsilon < \alpha < 1/8$ (`L407`).
11. **P2-11 (Notation collision):** Renamed the convex Euclidean ball in Theorem 2(1) from $K$ to $\mathcal{B} := B_2(2(R+\sigma))$ (`L206`, `L209–L211`) so $K$ denotes only the sub-Gaussian constant in Part 1.
12. **P2-12 (`verify.py` hardening):** Expanded `verify.py` from 7 to 8 suites (all passing, `exit 0`):
    - **New Test 8 (Lemma 1):** Tests exact 1D gate margins ($\sqrt{3/2}/2 < 1 < \sqrt{3/2}$), empirical gate accept/reject on ill-conditioned $\kappa = 10^4$ data (200/200 accept, 200/200 reject), intermediate-gap bound, and zero-leakage expectation decomposition.
    - **New Test 4c–4d (Theorem 3 completeness & general formula):** Reproduces the old radius failure (142/300), verifies the shrunk radius $\tau/(4L_\psi)$ passes 300/300 (including with $\tau/4$ noise and for logistic regression), and checks all general-formula logarithms $\ge 1$ on Fable's $V = 10^4$ corner case.
    - **New Test 5c (Theorem 4 tail/truncation, $\delta$ range, $E_1^c$):** Verifies the Stein tail bound (exact Mills'/Chernoff proof + Monte Carlo), truncation integral, non-vacuous $\delta \le c\varepsilon/(d\ln(ed/\varepsilon))$ including $d = \varepsilon = 1$, and combined $E_1^c$ bound.
    - **All 3 previously missed mutations now caught:** (i) Stage-2 `C_R1: 4 -> 1` fails explicit `G subset [-2*R1, 2*R1]` containment in Test 3b; (ii) Theorem 1 `c1 -> 2*c1` fails the soundness-linked inversion check in Test 1b; (iii) `LINE_Q` `Q = lcm(1..k) -> 1` fails both exact low-denominator peak cancellation and the $k=6$ spectral sup check in Test 7c. All 4 targeted mutations were directly executed and verified to fail.
