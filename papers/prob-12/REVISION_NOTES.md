# Revision Notes: Point-by-Point Response to Referee Report

We thank the referee for an unusually thorough and penetrating review. Every defect, gap, and overstatement identified in [REFEREE_FABLE.md](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-12/REFEREE_FABLE.md) has been addressed in the revised [SOLUTION.md](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-12/SOLUTION.md) and [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-12/verify.py). Below is a point-by-point summary of all changes.

---

## 1. Corollary 4B / "Theorem 4" Barrier — Withdrawn & Replaced by Remark 4
- **Referee finding:** Corollary 4B was false as a general barrier (variable batch sizes evade it, e.g., $B_1 = n$ plus $\sqrt{n}$ rounds of $B_t = \sqrt{n}$ at $d=n$; the variance condition $\sigma_{\mathrm{tot}}^2/T \lesssim \alpha^2 L^2$ is an upper-bound template assumption not forced jointly with depth $\sqrt{d}$; Carmon et al.'s ReSQue is already outside the private-oracle model).
- **Revision:** Removed Corollary 4B completely from the Verdict, Executive Summary, and Comparison Table. Demoted Section 6.2 to **Proposition 4** (repaired folklore-level subsampling noise floor) plus **Remark 4**, explicitly restricting the $\tilde{\Omega}(n^{5/4})$ observation to uniform-batch master templates, presenting the variable-batch counterexample ($Q \approx 2n$ at depth $\sqrt{n}$), noting the lack of a joint hard instance, and crediting Menart–Nikolov's $\tilde{\Omega}(n)$ as the sharpest rigorous private-proxy-oracle lower bound at $d = n$.

## 2. Theorem 2 — Upgraded from Sketch to Complete Self-Contained Proof; Unsupported Risk Claims Dropped
- **Referee findings:** (i) The multilevel proximal oracle $\mathcal{O}_{\mathrm{pg}}$ was omitted; (ii) Poisson subsampling broke conditional unbiasedness of Carmon et al.'s with-replacement inner loop; (iii) Carmon et al. arXiv v2 Prop. 9 has a top-level bias gap ($\frac{\sqrt{d}}{\beta\sqrt{T n}}$ rather than $\frac{\sqrt{d}}{\beta n}$), failing when $KT \gg n$; (iv) "exact minimax risk" and "pure RDP on ReSQue" claims were unsupported; (v) "shaves $1/\varepsilon$ everywhere" should say "off the second term".
- **Revision (Section 5):**
  1. **Lemma 2A (Unified Subsampled / Multi-Epoch DP):** Preserves i.i.d. sampling **with replacement** and converts Carmon et al. Lemma 5 directly into $(\varepsilon_{\mathrm{call}}, \delta_{\mathrm{call}})$-DP with $\varepsilon_{\mathrm{call}} \le 4 C_{\mathrm{amp}} \beta \frac{N}{n}\ln^{3/2}(4k/\delta_{\mathrm{call}})$ for **both** $N \le n/60$ (via Lemma 6 coupling + elementary mixture amplification) and $N > n/60$ (via Chernoff multiplicity bound directly into Lemma 5), with no $\beta = O(\varepsilon)$ restriction.
  2. **Lemma 2B (Extended Multilevel Estimator):** Extends Algorithm 4 to $2^{j_{\max}} = \Theta(K)$ levels ($N_j = 2^j T_3$, $\tilde{\beta}_j = 2^{-j/2}\beta$), repairing the top-level bias gap in Carmon et al. arXiv v2 Prop. 9 across all regimes (including $K T_3 \gg n$).
  3. **Calibration & Pre-Sampling:** Sets $\beta = \min\!\left\{\frac{c_1}{\ln^2(n/\delta)},\; \frac{c_2 \varepsilon n\sqrt{K}}{\kappa^2\ln^4(n/\delta)}\right\}$, pre-samples all geometric draws $\{J_{t,m}\}$ independently of the dataset (aborting to $0$ on the rare bad event $\mathcal{G}^c$), verifies $\max_j \varepsilon_{\mathrm{call}}(j) \ll \varepsilon \le 1$, applies heterogeneous advanced composition (Kairouz–Oh–Viswanath 2015 / Murtagh–Vadhan 2016), and verifies $\frac{\kappa^3\sqrt{d}}{\varepsilon n} \le \kappa^2$ so no $1/\varepsilon$ reappears.
  4. **Risk & Scope Claims:** Dropped all unsupported "exact minimax risk" and "pure RDP on ReSQue" bullets. Theorem 2 now states excess risk $O(RL(\frac{1}{\sqrt{n}} + \frac{\sqrt{d}\ln^{4.5}(n/\delta)}{\varepsilon n}))$, near-linear regime $d \lesssim \min(\sqrt{n}, \varepsilon^2 n / \operatorname{polylog}(n/\delta))$, and shaving $1/\varepsilon$ **off the second term** of Carmon et al. (2023).
  5. **Grid Verification:** `verify.py` Exp 2D asserts all 6 constraints of Theorem 2 across 420 $(a, b)$ regime points with zero violations.

## 3. Lemma 1 — Derived Constant, Degenerate Range, Self-Contained RDP Proof, & Attribution
- **Referee findings:** (i) $C_1 = 8\sqrt{2}$ did not follow from the proof; (ii) $Tq \le \delta$ was degenerate; (iii) "tight" overstated the floor given the $\ln(n/\delta)$ gap vs. Proposition 4; (iv) Lemma 1(2) cited MTZ19 Thm 11 without checking hypotheses and failed to cover the $\ln(1/\delta)/\varepsilon \gg 1/q$ corner; (v) Part 1 is the Bassily–Smith–Thakurta (2014) argument.
- **Revision (Section 3):**
  1. Rebalanced Lemma 1(1) using the sharper reverse bound $\delta_1 = q\delta_0$ and $\delta_0 = \frac{\delta}{6\max(1, Tq)}$, deriving verbatim
     $$\sigma_{\mathrm{rel}} \ge \max\!\left\{\sqrt{\ln\!\left(\frac{8\max(1, Tq)}{\delta}\right)},\; \frac{8q\sqrt{T\ln(2/\delta)\ln(8\max(1, Tq)/\delta)}}{\varepsilon}\right\},$$
     valid for all $T \ge 1, q \in (0, 1/2], \varepsilon \in (0, 1], \delta \in (0, 1/2)$ (verified across 400 grid points in Exp 2A, $\max \varepsilon_{\mathrm{tot}}/\varepsilon = 0.4319$). Dropped the word "tight" and explicitly noted the $\ln(n/\delta)$ gap vs. Proposition 4.
  2. Replaced the bare MTZ19 citation in Lemma 1(2) with a **complete, self-contained proof** from the Gaussian-linearization identity $\mathbb{E}_Z[(1 + qY)^\lambda]$ (splitting at $Z_1 = \min(s, s\ln(1/q))$ and $s\ln(1/q)$ for both $\lambda q / s \le 1$ and $\lambda q / s > 1$, plus 2-step RDP group privacy), proving $\sigma_{\mathrm{rel}} \ge \max\{2,\; 8\sqrt{\frac{\ln(1/\delta)}{\varepsilon\ln(1/q)}},\; 26\frac{q\sqrt{T\ln(1/\delta)}}{\varepsilon}\}$ unconditionally for all $q \in (0, 1/2]$ including $\lambda \gg 1/q$ (verified in Exp 2B up to $\lambda q = 1000$).
  3. Explicitly credited Bassily–Smith–Thakurta (FOCS 2014, Thm 2.1) + BBG18 + DRV10, framing our contribution accurately as identifying KLL21 Lemma 4.4 and Carmon et al.'s $\beta = \tilde{\Theta}(\varepsilon)$ as RDP-accounting artifacts.

## 4. Theorem 1 — Step 3 Fix, Late Phases ($B_i > n_i/2$), & Exact Comparison Regimes
- **Referee findings:** (i) Step 3 falsely remarked that $\varepsilon_0 = 1$ suffices in the statistical regime; (ii) $B_i > n_i/2$ violated Lemma 1's $q \le 1/2$ hypothesis; (iii) "beats Carmon et al. whenever $\varepsilon \ll n^{-1/22}$" held only at $d = \varepsilon^2 n$ (uniform statement needs $\varepsilon \lesssim n^{-1/15}$); (iv) Theorem 1's status as a **private-proxy-oracle** improvement over $\min(\text{AFKT21}, \text{KLL21})$ was under-claimed.
- **Revision (Section 4):**
  1. Replaced the false $\varepsilon_0 = 1$ remark in Step 3 with the direct composition-noise bound $\frac{4d\sigma_{\mathrm{rel}, i}^2}{B_i^2 T_i} \lesssim \frac{d\ln(n/\delta)}{B_i^2 T_i} + \frac{d\ln(2/\delta)\ln(n/\delta)}{\varepsilon^2 n_i^2}$, which is $\le O(1/n_i)$ whenever $d \le \frac{\varepsilon^2 n_i}{C\ln(n/\delta)\ln(2/\delta)}$.
  2. Added an explicit full-batch switch ($B_i = n_i$ with standard Gaussian RDP composition $\sigma_{\mathrm{rel}, i} = \frac{2\sqrt{T_i\ln(2/\delta)}}{\varepsilon}$) whenever $B_i^{\mathrm{raw}} > n_i/2$.
  3. Corrected the Carmon et al. comparison: uniform dominance over all $d \in [1, \varepsilon^2 n^2]$ holds iff $\varepsilon \lesssim n^{-1/15}$; at the peak $d = \varepsilon^2 n$ iff $\varepsilon \ll n^{-1/22}$; pointwise conditions stated explicitly and verified in Exp 4.
  4. Highlighted Theorem 1 as an elementary **private-proxy-oracle** method (using KLL21's template) improving the best known private-proxy-oracle rate for all $d < n$.

## 5. Theorem 3 — Exact Finite-$T$ Averaged Iterate, Linear $f_1$, Diameter $R$, & Attribution
- **Referee findings:** (i) Angle bound $|\theta_t| \le 1/\sqrt{t}$ failed at $t = 2$; (ii) averaged-iterate bound held asymptotically ($T \to \infty$), not with $(1-\epsilon)\frac{4}{3}$ for every $T \ge 1$; (iii) $f_1$ is linear (not $L|\langle u, w\rangle|$ with concave $-f_1$), and $R$ was diameter vs. radius; (iv) $d = 1$ was mostly subsumed by Bassily–Guzmán–Menart (2021, Thm 6); (v) clearly distinguish SGD stability transition from DP-SCO complexity.
- **Revision (Section 2):**
  1. Used $\mathcal{W} = B(0, R/2)$ (diameter $R$, $\eta \le \frac{R}{4L\sqrt{T}}$) and stated explicitly that $f_1(w) = -Lw_1, f'_1(w) = +Lw_1$ are linear while $f_t(w) = L|\langle u_t, w\rangle|$ for $t \ge 2$.
  2. Proved the exact finite-$T$ inductive angle bound $|\theta_t| \le \arctan(\frac{1}{(1-2\epsilon')\sqrt{t-1}})$ ($t \ge 2$) and exact finite-$T$ averaged-iterate bound $\ge (1-\epsilon)\frac{2\eta L}{T}(1 + \frac{2}{3}(T-1)^{3/2}) \ge (1-\epsilon)(1 - \frac{3}{2T})\frac{4}{3}\eta L\sqrt{T}$ for every $T \ge 1$ (and $\ge (1-\epsilon)\frac{4}{3}\eta L\sqrt{T}$ for $T \ge T_0(\epsilon)$).
  3. Credited Bassily–Guzmán–Menart (2021, Theorem 6) for $O(n\log n)$ in $d = 1$ via GLM reduction, and explicitly noted in both abstract and Section 2 that Theorem 3 is a phase transition in 1-pass SGD argument stability rather than DP-SCO complexity.

## 6. Proposition 4 — Repaired Tail Exponent, Null-Probability Bound, & $q \le 1/4$
- **Referee findings:** (i) Tail exponent had $2\ln(2/q)$ instead of $\ln(2/q)$; (ii) null probability was not bounded and blows up for $T \gg 1/q$; (iii) needed explicit $q \le 0.28$.
- **Revision (Section 6.2):** Added $q \le 1/4$ and $T \ge \lceil 1/q \rceil$; expanded $\frac{(x^*)^2}{2\sigma^2} \ge \ln(2/q) + \frac{1}{2}\ln C$; proved $\frac{e^\varepsilon}{\sqrt{C}} \le 1$ for all $q \le 1/4, \varepsilon \le 1$ (from $(e^\varepsilon-1)(3-e^\varepsilon) \ge 0$); truncated via post-processing to $k = \lceil 1/q \rceil$ steps to prove $\Pr_{\mu^{\otimes k}}[E] - e^\varepsilon\Pr_{P^{\otimes k}}[E] > 0.606 - 0.125 = 0.481 > 2/5$ (verified in Exp 2C across 75 grid points, min gap `0.5990`).

## 7. Literature Attribution & Table Corrections
- Fixed **AFKT21** row to published $\tilde{O}(\min(n^{3/2}, \varepsilon n^2/\sqrt{d}))$.
- Added separate **Menart–Nikolov (2025/2026, Thm 2)** row for re-tuned DP-SGD $\tilde{O}(\min(n\sqrt{d}, \varepsilon^2 n^2/\sqrt{d}))$ and credited them for proving tightness against their private-proxy-oracle lower bound for $d \gtrsim \varepsilon^{4/3} n^{4/3}$.
- Fixed **KLL21** row to explicit $\varepsilon$-dependent $\tilde{O}(\min(n^{5/4} d^{1/8}\sqrt{\varepsilon}, \varepsilon n^{3/2}/d^{1/8}))$.
- Added **BGM21 (Thm 6)** row for $d = 1$ ($O(n\log n)$) and cited **Choquette-Choo–Ganesh–Thakurta (2024)** for $O(1)$-smooth losses.
- Re-attributed Lemma 1(1) to **BST14** and Theorem 1's algorithm to **KLL21**.

## 8. Verification Script (`verify.py`) Improvements
- Rewrote `verify.py` in **100% pure Python standard library** (zero third-party packages), so default `python3 verify.py` runs out of the box and exits 0 in ~3.5 seconds.
- Added adversarial non-collapsing kink & slope tests in Exp 1A, finite-$T$ angle & avg-iterate assertions in Exp 1B, Huber & 20-D assertions in Exp 1C, full grid assertions for Lemma 1(1) (Exp 2A), Lemma 1(2) (Exp 2B), Proposition 4 multi-step truncation (Exp 2C), and Theorem 2 multilevel constraints (Exp 2D).
- Disclosed transparently in Exp 2A that exact RDP beats BBG+DRV at $\varepsilon = 1$ ($1.10$ vs. $2.72$) while BBG+DRV wins by $>10\times$ at $\varepsilon = 10^{-3}$.
- Replaced the heuristic `max(2.0, ...)` noise in Exp 3B with **exact Lemma 1(1) calibrated noise** (plus full-batch Gaussian when $B_i^{\mathrm{raw}} > n_i/2$) and labeled Exps 3A–3B as empirical illustrations and Exp 4 as formula evaluations with dominance assertions.
