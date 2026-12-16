# Revision Notes — Response to Referee Report (`REFEREE_FABLE.md`)

We thank the referee for the thorough, line-by-line audit of `SOLUTION.md` and `verify.py`. Every issue flagged in `REFEREE_FABLE.md` has been addressed in the revised [SOLUTION.md](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-17/SOLUTION.md) and [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-17/verify.py). Below is a point-by-point summary of all revisions.

---

## Point-by-Point Response

### 1. [Must Fix — False/Unsupported Claim] Withdrawn Preprint `arXiv:2304.07239` (Arora–Chung–Li–Tan)
- **Referee concern:** Executive Summary item 3, the Before/After table row "Black-box separation from $\mathsf{KA}$", and §3(1) relied on `arXiv:2304.07239`, which was withdrawn by its authors (v3, 29 Aug 2023) as unproven.
- **Revision:** Deleted **all** references to `arXiv:2304.07239` and **all** claims that Key Agreement cannot reach $[n^{1/4}, o_\varepsilon(\sqrt{n}))$ or that this provides evidence that all $o_\varepsilon(\sqrt{n})$-error protocols imply $\mathsf{OT}$. Executive Summary item 3, the Before/After table, and §3(1) now state honestly that no black-box separation of two-party CDP inner product from $\mathsf{KA}$ is known, and that whether $\mathsf{KA}$ (or an intermediate primitive) suffices anywhere in $[n^{1/4}, o_\varepsilon(\sqrt{n}))$ remains completely open, matching [HMSTY25, §1.2].

### 2. [Must Fix — Missing Hypothesis] Independence of $R$ in Theorem 3B
- **Referee concern:** Theorem 3B stated only that $R$ is sampled from any distribution "independent of $Y$", which does not ensure $\eta \perp \widehat{Y}_{-R}$ in Step 1 of the proof (it also implicitly relied on $R$ being independent of $(X, e)$ in Step 2's hypergeometric symmetry).
- **Revision:** Updated Theorem 3B Step 2 to require that Alice samples $R \in \{0, 1\}^n$ from any distribution **independent of the channel outputs $((X, U), (Y, V))$** (in particular, independent of $(X, Y, \eta, e)$, computed from fresh local coins only; satisfied by Protocol 6.1). This makes both Step 1 ($\eta \perp (R, \widehat{Y}_{-R})$) and Step 2 ($X_{-R} \perp (Y, R, X_R, e, \text{Bob's coins})$) completely rigorous. Also tightened the $m \in \{0, 1\}$ boundary cases by defining $\beta := \Pr[d_H > \tau(m) \mid b = 1]$ (strict inequality) and treating $m = 0$ and $m = 1$ explicitly.

### 3. [Fix — Wrong Intermediate Identity] Theorem 3A Proof
- **Referee concern:** The proof claimed $\langle W_R, Y_R^{(I)} \rangle = |R| - 2 + S$ instead of $|R| - 2 + S - 2\eta_I Y_I$.
- **Revision:** Corrected the identity to $\langle W_R, Y_R^{(I)} \rangle = |R| - 2 + S - 2\eta_I Y_I$ and explicitly showed that $S' := S - 2\eta_I Y_I \stackrel{d}{=} S$ conditioned on $(R, Y)$ by symmetry and independence of $\eta_I \sim \mathrm{Lap}(2/\varepsilon)$, yielding the exact difference $\Pr[S \ge -1 \mid |R|] - \Pr[S' \ge 1 \mid |R|] = \Pr[-1 \le S < 1 \mid |R|]$. Also clarified that Theorem 3A holds for any fixed $\varepsilon > 0$ and sufficiently large $n$ (depending on $\varepsilon$), and matches Theorem 1 up to constants for $\varepsilon = O(1)$ (not matching $e^\varepsilon$ vs. $\varepsilon$ for growing $\varepsilon$).

### 4. [Fix — Overclaim & Scope] Theorem 3B Interpretation
- **Referee concern:** "No protocol in this class can realize a non-trivial AWEC" overclaimed because $p + q \ge 1 - \eta$ does not by itself make a channel trivial, and the fact that $C_{\mathrm{priv,asym}}(\ell)$ yields $\mathsf{OT}$ directly via $(Y, U_1)$ should be stated up front rather than only in §3.
- **Revision:**
  - Replaced the conclusion of Theorem 3B with the exact statement: for **every** fixed constant AWEC target $(\alpha, p, q)$ with $p + q < 1$ (including [HMSTY25]'s $(0.001, 0.001, 0.001)$ and any target satisfying Wullschleger's sufficient amplification condition), every protocol in this class fails on $C_{\mathrm{priv,asym}}(\ell)$ once $\ell \ge C\,n^{1/4}/\sqrt{\varepsilon}$.
  - Stated **up front** in both the Executive Summary and an explicit "Remark on Scope" immediately after Theorem 3B that $C_{\mathrm{priv,asym}}(\ell)$ trivially yields $\mathsf{OT}$ directly from $(Y, U_1)$, so Theorem 3B is a barrier for the Protocol 6.1 / perturbed-reveal AWEC proof strategy rather than a complexity barrier for Open Problem #17, and noted the $\varepsilon$-dependence caveat ($n^{1/4}/\sqrt{\varepsilon}$ vs. $e^{-c_1'\varepsilon} n^{1/4}$, matching up to constants for $\varepsilon = O(1)$).

### 5. [Fix — Labeling, Title, Verdict, and Table]
- **Referee concern:** The title ("Exact Cryptographic Complexity …"), verdict ("PROVED (Major Partial / Tighter Bound)"), and "tight at $\Theta(\varepsilon/\sqrt{n})$" table entry overstated what was solved.
- **Revision:**
  - Retitled `SOLUTION.md` to *"Open Problem #17: Improved Threshold ($O_\varepsilon(n^{1/6}) \to O_\varepsilon(n^{1/4})$) and Perturbed-Reveal Barrier for Two-Party CDP"*.
  - Changed the verdict to `OPEN — Improved Bound ($O_\varepsilon(n^{1/6}) \to O_\varepsilon(n^{1/4})$); Open Gap Narrowed to $[n^{1/4}, o_\varepsilon(\sqrt{n}))$`.
  - Framed the document explicitly as a tightening note; qualified the table entries for Theorem 1 and $k$ as "tight up to constants for $\varepsilon = O(1)$".

### 6. [Nits — Theorem 3B Precondition, PPT Realizability, and Minor Citations]
- **Precondition for $\eta < 0.004$:** Unified the precondition in Theorem 3B to $\ell \ge \max\bigl(\frac{4\ln(\max(1000, 4/\eta))}{\varepsilon},\; C_\eta \frac{n^{1/4}}{\sqrt{\varepsilon}}\bigr)$ with $\ell' := \ell / \ln(\max(1000, 4/\eta))$ and $C_\eta := \frac{2^{15/4}}{999}\eta^{-3/4}$, so both $\ell' \ge 4/\varepsilon$ (privacy) and $\Pr[|e| > \ell] = \min(0.001, \eta/4)$ hold cleanly for all $\eta \in (0, 1/2)$.
- **PPT realizability via $\mathsf{OT}$:** Added an explicit remark explaining that replacing continuous $\mathrm{Lap}(b)$ with truncated discrete Laplace $\mathrm{DLap}(e^{-1/b})$ yields a finite-precision PPT $(\varepsilon, \mathrm{negl}(\kappa))$-CDP realization via semi-honest MPC from $\mathsf{OT}$, preserving pure $(\varepsilon, 0)$-DP of the ideal functionality while satisfying $\mathrm{Var}(\mathrm{DLap}(e^{-1/b})) = \frac{1}{2\sinh^2(1/(2b))} < 2b^2 = \mathrm{Var}(\mathrm{Lap}(b))$ strictly.
- **Citations & minor notes:** Cited [HMSTY25] accurately as CRYPTO 2025, Part IV, LNCS pp. 174–206 (arXiv:2502.15629 v2); noted Protocol 6.1's $\lfloor \cdot \rfloor$ vs. §6.1's $\lceil \cdot \rceil$ and $\ell \ge 1$ w.l.o.g. so $k \ge 1$; softened the Eq. (14) collision remark to accurately describe it as a rigor tightening; reframed §3(2) explicitly as an informal information-theoretic remark (noting unbounded-computation IT-$\mathsf{OT}$ completeness says nothing about efficient black-box reductions).

### 7. [`verify.py` Revisions]
- **Referee concern:** Test 2 evaluated stylized formulas without running an algorithm; none of the suites executed Theorem 1's algorithm $\mathsf{G}_{\gamma,n}^F$ on an actual concrete $(Z, W, F)$ instance; Test 6 was an informational table rather than a test.
- **Revisions to [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-17/verify.py):**
  - Clearly labeled `verify.py` (in both its docstring and §5 of `SOLUTION.md`) as a numerical consistency harness rather than a formal proof check.
  - **Test 2:** Relabeled accurately as an analytic formula comparison on synthetic $(D, \Delta)$ distributions, comparing [HMSTY25]'s Lemma C.4 Markov scale $2/(n(\gamma/16)^2)$ and a stylized fixed-threshold stand-in against Theorem 1's exact distribution-agnostic bounds (at $\gamma = 1.5 \times 10^{-3} \in (4(1+e^{0.5})/\sqrt{n},\, n^{-1/3})$).
  - **Test 3:** Updated to use the exact Theorem 1 grid size $M = 4n^2$ and exact analytic bounds $\frac{4}{\sqrt{n}} + \frac{1}{2n^2}$ and $\gamma - \frac{4}{\sqrt{n}} - \frac{1}{2n^2}$.
  - **New Test 4 (End-to-End Concrete Execution of $\mathsf{G}_{\gamma, n}^F$):** Runs the **literal Steps 1–4 algorithm $\mathsf{G}_{\gamma, n}^F(I, Z_{-I}, W)$** (with $Z_I$ masked out, $M = 4n^2$, and exact $s = \lceil 32\ln(24n^2)/u^2 \rceil$) on the concrete instance $n = 2500$, $W = (S, Z_S)$ ($|S| = 1500$), $F(r, z_r, w) = \mathbf{1}[(z_r)_{r \cap S} = w_{r \cap S}] \cdot \mathrm{Maj}(r_{0..98})$ (measured advantage $0.1520 \ge \gamma = 0.12$). Over 250 full trials ($2{,}991{,}795$ real bitstring oracle queries), empirical $\Pr[\text{hit}] = 0.5040 \ge 0.0400$ and $\Pr[\text{err}] = 0.0000 \le 0.0800$.
  - **Test 5 (Theorem 3B):** Updated Alice's detector to use **one fixed $d_H$-independent threshold** $m - \tau$ (matching Theorem 3B's actual attacker $\widehat{\mathsf{A}}$, rather than a $d_H$-dependent threshold), and added a check of the discrete-Laplace variance bound $\mathrm{Var}(\mathrm{DLap}(e^{-1/b})) < 2b^2$.
  - **Test 6 (Theorem 3A):** Updated to sample random $|R| = 1 + \mathrm{Bin}(n - 1, 1/2)$ conditioned on $R_I = 1$ and directly evaluate $F(R, Y_R, W)$ vs. $F(R, Y_R^{(I)}, W)$ using the corrected $-2\eta_I Y_I$ identity.
  - **Scaling Table:** Explicitly separated and labeled as `INFO TABLE (not a test)`.
  - Verified clean execution via `python3 -I verify.py` (all 6 suites pass, exit code `0`, ~11.0 s wall time).
