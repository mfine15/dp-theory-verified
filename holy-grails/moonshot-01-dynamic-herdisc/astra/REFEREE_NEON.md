# Hostile Referee Report (Gemini 4 Neon) — Grand Moonshot #1

**Manuscript audited:**
- [`SOLUTION.md`](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/moonshot-01-dynamic-herdisc/astra/SOLUTION.md)
- [`verify.py`](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/moonshot-01-dynamic-herdisc/astra/verify.py)

**Independent adversarial attack script:**
- [`/tmp/moonshot01_neon_attack.py`](/tmp/moonshot01_neon_attack.py)

**Verdict:** **`MINOR REVISION`**

---

## 0. File Integrity Verification (SHA-256)

Neither `SOLUTION.md` nor `verify.py` was modified at any point during this audit.

| File | Start SHA-256 | End SHA-256 | Match |
| :--- | :--- | :--- | :---: |
| `SOLUTION.md` | `4372b7c03103a7d2760328b83ada487f6c699bf27fee01499b3aa660f7eb46b4` | `4372b7c03103a7d2760328b83ada487f6c699bf27fee01499b3aa660f7eb46b4` | **VERBATIM** |
| `verify.py` | `039553f53ad71ec4fddc8bb1a2b5381c2e2a5be79a3d6becfbf9b15a179fb65f` | `039553f53ad71ec4fddc8bb1a2b5381c2e2a5be79a3d6becfbf9b15a179fb65f` | **VERBATIM** |

Existing `verify.py` exited with code `0` (`PASS`, including 31,400 turnstile secant checks). Independent adversarial script `/tmp/moonshot01_neon_attack.py` executed all five attack suites and exited with code `0`.

---

## 1. Executive Summary & Per-Result Survival Table

This manuscript is unusually disciplined, mathematically dense, and self-critical. Unlike typical overreaching drafts on open problems, it honestly reports a **partial resolution**, explicitly delimits where domain hypotheses matter, isolates the exact gap remaining for event-level turnstile distinct counting ($T^{1/4}$ vs $T^{1/3}$), and checks every citation against live arXiv records.

After line-by-line hostile proof checking and five independent computational attack suites, **no P0 (fatal) flaws or counterexamples were found**. Every main theorem (Theorems 1–5) and the $n^{1/4}$ nonlinear-vs-affine separation survive. However, the audit identified **four P1 issues** (scope/quantifier clashes, an unstated nonlinear generalization used in Section 6, omitted telescoping/serialization details in the adaptive finite game, and missing landmark citations / inline attribution in Sections 6 and 8) and **five P2 nits**.

| Result / Claim | Section | Status | Highest Issue | Summary of Hostile Audit |
| :--- | :---: | :---: | :---: | :--- |
| Overlap Lemma & Theorem 1 (common covariance lower bound) | §2 | **SURVIVES** | None | Sharp constants ($h = 2(1-\delta)/(1+e^\varepsilon)$, factor $1/2$ tight at $\varepsilon=\delta=\beta=0$). Works for arbitrary biased/nonlinear/non-Gaussian mechanisms. |
| Translation-rich $G/(\varepsilon+\delta)$ characterization & adaptive Gaussian upper bound | §2 | **SURVIVES** | **P1-2** | Grid-tested over $[0,1]\times[0,1/10]$ including $s=1/8$ discontinuity ($\min(h_k-2\beta)=0.3841$). Adaptive Cholesky martingale, $\chi^2$-TV bound, and dual-causal Gram–Schmidt all verified. Needs nonlinear causal wording for §6's invocation (**P1-2**). |
| Theorem 2 (shrinking-privacy bias–factorization $J_s(A)$ on $\{0,1\}^n$) | §3 | **SURVIVES (with scope fix)** | **P1-1** | Hellinger inequality (2), correlated logistic Gaussian integration by parts, Jensen + $p'_j\le\min(p_j,1-p_j)$ covariance domination, and elementary nearest-point minimax separation are all airtight. **P1-1:** Theorem 2 omits "over causal mechanisms" while §1 defaults lower bounds to non-causal; we demonstrate a strict causal-vs-offline gap on $P_2, P_4$. |
| Nonlinear vs. affine-mean $n^{1/4}$ separation on $H_n$ | §4 | **SURVIVES** | **P2-4** | All four bounds airtight. Peeling exponential mechanism + Laplace + clipping privacy and error verified empirically and analytically; affine-mean $\ell_1 + \text{nuclear}$ lower bound defeats arbitrary shifts $a$, non-Gaussian noise, and correlated outputs. |
| Theorem 3 (universal finite cone criterion, moment version, dual polar, anonymous $2T$ reduction) | §5 | **SURVIVES (with detail fixes)** | **P1-3** | Soundness, completeness, infimum attainment, Fourier–Motzkin computability for rational $(f,\beta,\delta,a)$, factor-2 sharpness, and adaptive $2T$ coupling (verified to $5.5\times 10^{-17}$) all hold. Adaptive real-answer rounding needs explicit stateful-telescoping and simultaneous-release wording (**P1-3**). |
| Turnstile rates ($\widetilde{O}(T^{1/3})$, $\Omega(T^{1/4})$ event, $\widetilde{\Theta}(T^{1/3})$ item, pure $\widetilde{\Theta}(\sqrt{T})$) | §6 | **SURVIVES** | **P1-2, P1-4** | All proofs and constants verified (including worst-case conditioning $|g(p)-np|\le 2n/100$ in fingerprinting). Needs explicit inline attribution to [2306.06723, 2408.11637] (**P1-4**) and nonlinear adaptive lemma (**P1-2**). |
| Theorem 4 (prefix-consistent all-secant $\widetilde{\Theta}(T^{1/4})$ turnstile barrier) | §6.1 | **SURVIVES** | **P2-1, P2-2, P2-3** | Both $1[c>0]$ and $1[c\ne 0]$, promotion-order prefix consistency, right norm $\le 1$, and exact reconstruction verified to $1.4\times 10^{-17}$ on adversarial oscillating/negative streams. Consequence for all-distance PSD relaxations and opposite-extreme common-moment $\sqrt{T}$ gap verified. |
| Theorem 5 (nearly affine private cube encoding $T^{1/4}+\eta$ barrier) | §6.2 | **SURVIVES** | None | Fourier level-1 projection, Bessel bound $\|B_t-A_t\|_2\le 2\eta$, anchor block factorization $s\sqrt{\lceil T/L\rceil}$, quadratic residual bound, and irregular checkpoint subset extension all verified. |
| Literature & novelty claims | §8 | **PASSES VERIFICATION (incomplete)** | **P1-4** | All 19 cited arXiv IDs (including late-2026 papers) verified live as real and accurately described. Missing Fichtenberger–Henzinger–Upadhyay (2202.11205), Dagan–Kur (2012.03817), DNPR (2010), Steinke–Ullman (1501.06095). |

---

## 2. Detailed Issue Register (Strictly Classified)

### P0 Issues (Fatal / Broken / Counterexample)
*None found.*

---

### P1 Issues (Significant Gap / Scope Error / Omission — Repairable)

#### **P1-1: Causal vs. Offline Scope Clash in Theorem 2 (Section 1 line 14 vs. Section 3 lines 89–98)**
- **Location:** `SOLUTION.md` lines 14, 89, 93–98, 113.
- **Problem:** Section 1 (line 14) establishes a global convention: *"All mechanisms have arbitrary state, can use bias, and are required to be causal **only for upper bounds unless specified**."* Theorem 2 (lines 93–97) then states
  $$c J_{\varepsilon+\sqrt\delta}(A) \le \inf R_w \le (1/2 + \varepsilon\sigma) J_\varepsilon(A)$$
  without specifying in the theorem statement that $\inf R_w$ is taken over **causal** mechanisms, even though $J_s(A)$ restricts $B$ to be causal (line 89) and the proof relies on causality of the mechanism at line 113 (*"Causality forces the required zeros"*).
- **Hostile Attack Result:** Even when $A$ itself is causal, dropping causality from $B$ yields a strictly smaller objective $J_s^{\text{offline}}(A) < J_s^{\text{causal}}(A)$. On $P_2 = \begin{pmatrix}1&0\\1&1\end{pmatrix}$ with uniform weights at $s = 1/\sqrt{2}$, the non-causal rank-1 matrix $B = \frac{1}{2}\mathbf{1}\mathbf{1}^\top$ achieves $G_{\rm unif}(B)/s = D_{\rm unif}(P_2 - B) = 1/\sqrt{2} \approx 0.7071$ (since $P_2 - B$ has orthogonal rows of norm $1/\sqrt{2}$), whereas the best causal $B$ achieves $J_s^{\text{causal}}(P_2) \approx 0.7575$. On $P_4$ at $s = 0.5$, Attack Suite 2C obtains $J^{\text{causal}} = 1.2438$ vs. $J^{\text{offline}} = 1.0693$ (ratio $1.1632$). Analytically, Schur multiplication by $P_T$ bounds the general gap by $J_s^{\text{offline}}(A) \le J_s^{\text{causal}}(A) \le \gamma_2(P_T)\, J_s^{\text{offline}}(A) = O(\log T)\, J_s^{\text{offline}}(A)$, meaning a literal reading of Theorem 2 with Section 1's non-causal lower-bound convention is false for large $T$ whenever triangular truncation incurs a $\Theta(\log T)$ blowup.
- **Why Repairable:** Line 98 (*"and applies offline if the program drops causality"*) confirms the intended statement.
- **Required Fix:** Explicitly write *"over causal mechanisms"* in the formal statement of Theorem 2 (line 93), and separate the offline version as an explicit second sentence/corollary.

#### **P1-2: Unstated Nonlinear Generalization in Section 2's Adaptive Gaussian Proof Invoked by Section 6 (lines 71–76, 193)**
- **Location:** `SOLUTION.md` lines 71–76 (Section 2) and line 193 (Section 6).
- **Problem:** In Section 6 (line 193), adaptive privacy of the $b$-truncation mechanism is justified by: *"For adaptive inputs apply the predictable-shift proof to the stream of completed node answers, since their total squared difference along each common transcript is bounded as above."* However, Section 2 (lines 71–76) formulates the predictable-shift Cholesky proof strictly for a **linear** workload $A(x^0(Y) - x^1(Y))$, whereas the $b$-truncated node sums are a **nonlinear** causal function $w(x)$ of the stream!
- **Hostile Verification:** The density-ratio argument DOES generalize verbatim to any causal (possibly nonlinear) map $w(x) \in \mathbb{R}^m$ with $w_i(x)$ determined by the prefix before row $i$'s release and $\|L^{-1}(w(x^0(y)) - w(x^1(y)))\|_2 \le 1$ pathwise: the change of variables $\Phi_b(y) = \sigma^{-1} L^{-1}(y - w(x^b(y)))$ still has a lower-triangular Jacobian with constant diagonal $(\sigma L_{ii})^{-1}$, yielding the exact same predictable martingale $\sum d_i Z_i + \frac{1}{2}\sum d_i^2$.
- **Required Fix:** State the adaptive Gaussian privacy lemma in Section 2 for an arbitrary causal vector map $w(x)$ satisfying pathwise whitened sensitivity $\le 1$ (with $w(x) = Ax$ as the linear special case), so Section 6's invocation is logically self-contained.

#### **P1-3: Omitted Proof & Serialization Details in Section 5's Adaptive Finite Games (lines 175–179)**
- **Location:** `SOLUTION.md` lines 149, 175–179.
- **Problem:** Two non-trivial gaps appear in the adaptive finite game paragraph:
  1. **Stateful real-valued rounding soundness:** Line 179 asserts that clique rounding works for real answers in the adaptive high-probability game because an adversary reacting to rounded values can be simulated internally. However, a general real-valued mechanism $\mathcal{M}_{\text{real}}$ may maintain arbitrary internal state $S_t$ depending on the exact **unrounded** real outputs $Y_{<t}$ (not just the rounded cliques $C_{<t}$). The manuscript omits the key measure-theoretic telescoping step explaining why $\Pr_{\mathcal{M}_{\text{real}} \leftrightarrow \mathcal{A}_{\text{real}}}(C(Y) = c) = p_{x(c), c}$ still holds: namely, on the event $\{C_1(Y_1)=c_1, \dots, C_m(Y_m)=c_m\}$, the rounded-observing adversary's inputs at every step are deterministically equal to $(x(c))_t$, independent of the exact realization of $(Y_{<t}, S_{<t})$ inside the fiber $C_{<t}^{-1}(c_{<t})$. (Verified empirically in Attack Suite 4B for a stateful real mechanism remembering $Y_1$ directly.)
  2. **Simultaneous releases under serialization:** Line 149 serializes simultaneous scalar releases in public order with $U_{t_1} = U_{t_2}$. While lossless for oblivious streams, in the adaptive LP (lines 175–179) a *"deterministic legal pair strategy"* must be explicitly restricted so that inputs arriving at a given timestamp depend only on outputs released at **strictly earlier** timestamps—not on intermediate serialized scalar outputs sharing the same timestamp. Otherwise the adaptive LP over-constrains mechanisms for vector-valued simultaneous releases.
- **Required Fix:** Add two sentences making both the fiber-constancy telescoping step for stateful real mechanisms and the non-anticipation rule across serialized simultaneous releases explicit.

#### **P1-4: Missing Landmark Literature & Inline Attribution of Known Turnstile Rates (Sections 6 & 8)**
- **Location:** `SOLUTION.md` lines 187–197 (Section 6) and lines 255–266 (Section 8).
- **Problem:**
  1. **Omitted landmark citations:** Section 8 omits several foundational papers directly tied to the manuscript's theorems:
     - **Fichtenberger, Henzinger, and Upadhyay** (*"Constant Matters: Fine-grained Error Bound on Differentially Private Continual Observation"*, ICML 2023, arXiv:2202.11205) — introduced lower-triangular matrix factorization for continual counting and cb-norm bounds, directly preceding [2211.05006] and [2509.14334].
     - **Dagan and Kur** (*"A Bounded-Noise Mechanism for Differential Privacy"*, COLT 2022, arXiv:2012.03817) — sharp $\ell_\infty$ bounded-noise query release mechanisms.
     - **Dwork, Naor, Pitassi, and Rothblum** (STOC 2010) and **Chan, Shi, and Song** (TISSEC 2011) — foundational continual observation model and binary tree mechanism.
     - **Bun, Ullman, and Vadhan** (STOC 2014) and **Steinke and Ullman** (arXiv:1501.06095) — the fingerprinting lemma directly used in Section 6 (line 197) for the item-level $\Omega(T^{1/3})$ bound, as well as standard private peeling / sparse-vector top-$k$ selection literature behind Section 4's nonlinear upper bound.
  2. **Inline attribution in Section 6:** Section 6 presents full proofs of the $\widetilde{O}(T^{1/3})$ / $\widetilde{O}(\sqrt{w})$ flippancy upper bound, $\Omega(T^{1/4})$ event lower bound, and $\widetilde{\Theta}(T^{1/3})$ item-level lower bound without clarifying inline that these reproduce known rates from Jain–Kalemaj–Raskhodnikova–Sivakumar–Smith (2306.06723) and Henzinger–Sricharan–Steiner (2408.11637) (Section 8 only briefly mentions "event fourth-root obstruction and flippancy results" for 2306.06723 and "total flippancy" for 2408.11637, omitting their $\widetilde{\Theta}(T^{1/3})$ item-level rate). Although line 10 disclaims priority, standard COLT/STOC/FOCS practice requires clearly separating self-contained reproductions of known rates from the novel barrier theorems (Theorems 4 and 5).
- **Required Fix:** Add the omitted landmark citations to Section 8 and explicitly tag the introductory Section 6 bounds as self-contained reproductions of known rates from [2306.06723, 2408.11637] before contrasting them with Theorems 4 and 5.

---

### P2 Issues (Minor Nits & Polish)

- **P2-1 (`verify.py` test coverage gaps):** `verify.py` does not test (a) prefix consistency of $C_x$ in Theorem 4 (it indexes heavy rows by raw item ID `u` instead of promotion order and never compares Gram matrices across streams sharing a prefix with diverging continuations), (b) the combined nonzero presence convention $1[c \ne 0]$ with the $\sqrt{2}$ balancing rule across both orientations (note: combining two orthogonal copies of norm $B$ via $\sqrt{2}$ yields left row norm $\le 2B$, not $\sqrt{2}B$), (c) the adaptive LP of Section 5, or (d) the adaptive Gaussian martingale of Section 2. All four were independently verified in `/tmp/moonshot01_neon_attack.py`.
- **P2-2 (Theorem 4 finite ambient dimension for $r$):** Line 224 leaves the range of $r$ in the heavy left coordinates implicit. Since $|c_t(x, u)| \le T$, the eligible $r$ in $q_t$ satisfies $r \in \{1, \dots, T+1\}$ (independent of $|\mathcal{U}|$ when using promotion order $p \in \{1, \dots, H\}$). Stating this explicitly makes finiteness and universe-independence of the ambient space transparent.
- **P2-3 (Theorem 4 strict-turnstile intrinsic vs. ambient distance):** Line 205 notes that ambient distance $k(x, y)$ can be used for a strict promise. Worth adding one clause noting that intrinsic strict-turnstile graph distance satisfies $d_{\text{strict}}(x, y) \ge k(x, y)$, so the upper bound holds *a fortiori* for intrinsic distance as well (while the lower bound uses single-edit neighbors with $d_{\text{strict}} = k = 1$).
- **P2-4 (Section 4 minor remarks):** (a) The proof of the affine-mean lower bound on line 139 actually proves $R_* \ge \Omega(\min(n, \sqrt{n}/\varepsilon))$, not just $R_\infty$, whereas line 133 only notes the $R_*$ strengthening for the arbitrary lower bound; (b) at the lower boundary $\varepsilon = 1/n$, the peeling upper bound gives $O(n \log^{3/2} n)$ (matching $\widetilde{\Theta}(n)$ up to logs, though the trivial public midpoint already gives $n/2$).
- **P2-5 (Section 5 adaptive LP normalization & monotonicity):** In lines 175–179, explicitly note that (a) $U_{t-1} \subseteq U_t$ is used for causality of conditional transition ratios $p_{x, y_{\le t}} / p_{x, y_{<t}}$, (b) backward induction from $p_{\cdot, y_{\le t}} \in U_t$ and $\sum_y p_{x, y} = 1$ guarantees $\sum_y p_{x(y), y} = 1$ for every adaptive strategy, and (c) legal pair strategies may allow $x^0(y) = x^1(y)$ on some paths (contributing $0$ since $a \ge 1$).

---

## 3. Section-by-Section Hostile Audit Notes

### Section 2: Causal Linear Characterization
- **Overlap Lemma & Theorem 1:** Checked algebra: $P(S)+Q(S^c)=1+\mathrm{TV}$ and $Q(S)+P(S^c)=1-\mathrm{TV}$, yielding $1-\mathrm{TV} \ge 2(1-\delta)/(1+a)=h$. Restricting $\mu = P_x \wedge P_y$ to $G_x \cap G_y$ gives mass $\ge h - 2\beta$; integrating $(u-v)^2 \le 2u^2 + 2v^2$ yields (1) without linearity, unbiasedness, or causality. Averaging over pairs whose endpoint marginals average to a common $\pi$ yields Theorem 1. Even the constant $1/2$ is exact at $\varepsilon=\delta=\beta=0$ on a single bit.
- **Translation-rich group privacy (line 55):** Tested numerically across $[0,1]\times[0,1/10]$ including $s = \varepsilon+\delta \to 0^+$ and the jump $s = 1/8 \pm 10^{-7}$ (Attack Suite 1A). For $k>1$, $k\varepsilon \le 1/4$ and $\delta\sum_{j<k} e^{j\varepsilon} \le \frac{1}{4}e^{1/4} \approx 0.3210$; for $k=1$, $\delta_1 \le 0.1$ and $e^\varepsilon \le e$. Worst-case margin $\min(h_k - 2\beta) = 0.3841 > 0$ at $(\varepsilon,\delta)=(1, 0.1)$ and $\min(k s) = 0.125$. Compactness extension from finite $D_0 \subseteq D$ to bounded infinite $D$ and Schur-complement extension to zero-weight rows both checked and valid.
- **Upper bound & adaptive streams (lines 57–76):** Verified $\sigma = \min\{4\sqrt{\log(2/\delta)}/\varepsilon, 1/\delta\}$ across the entire domain (Attack Suite 1B). For $\sigma = 1/\delta$ and $\delta < 1/2$, adaptive $\chi^2$-to-TV bound $\frac{1}{2}\sqrt{e^{\delta^2}-1} \le \delta$ holds with large margin (max $0.266 < 0.5$ at $\delta=1/2$). For $R_\infty$, integrating the union tail $2me^{-t/2}$ above $t_0 = 2\log(2m)$ gives $\mathbb{E}[\max_i Z_i^2] \le 2\log(2m) + 2$ exactly. Adaptive Cholesky martingale verified via 10,000-trial Monte Carlo against a switching adaptive adversary (`E[exp(lam*d.Z - 0.5*lam^2*||d||^2)] = 1.0042`).
- **Dual-causal Gram–Schmidt (line 69):** Verified on 20 random rank-deficient causal matrices with tied release dates and gaps (Attack Suite 1C): because $A_{ij} = 0$ for future columns $j$, $R_{:j}$ is orthogonal to all earlier Gram–Schmidt basis vectors, making both $\tilde{L}$ and $\tilde{R}$ simultaneously causal while preserving left row norms and not increasing right column norms.

### Section 3: Shrinking-Privacy Bias–Factorization Invariant (Theorem 2)
- **Hellinger inequality (2) (lines 100–107):** Verified both cases ($H^2 \le 1/2$ and $H^2 > 1/2$ via overlap $h$). Adversarial discrete 3-point outlier distributions at the DP boundary (Attack Suite 2A) yield worst empirical constant $C = 2.2208$ across $\varepsilon \in [10^{-4}, 1], \delta \in [0, 0.1]$.
- **Logistic Gaussian integration by parts (lines 109–122):** Verified analytically and via 2D quadrature on correlated non-diagonal $Q = VV^\top$ with a nonlinear conditional mean $\mu(x)$ on $\{0,1\}^3$ (Attack Suite 2B: max identity error $3.87 \times 10^{-9}$). The trick $p'_j = p_j(1-p_j) \le \min(p_j, 1-p_j)$ maps the averaged neighbor variances into the single common covariance $S = \mathbb{E}[\mathrm{Cov}(Y \mid X)]$, independent of $j$. Consistency at $\varepsilon = \delta = 0$ aligns with Nesterov's $\pi/2$ SDP bound ($c_0 \approx 0.2066 < 1/(2\sqrt{\pi/2}) \approx 0.3989$).
- **Elementary minimax separation (line 123):** Compactness of the causal cost ball (after deleting zero-weight rows, which contribute zero to both $D_w$ and $G_w$ when zeroed in $B$), closedness of compact $+$ closed orthant, and nearest-point separation cleanly avoid invoking Sion's theorem.
- **Scope bug:** See **P1-1** above (strict gap $J_s^{\text{causal}} > J_s^{\text{offline}}$ confirmed in Attack Suite 2C).

### Section 4: Nonlinear vs. Affine-Mean $n^{1/4}$ Separation
- **General lower bound ($R_* \ge \Omega(\sqrt{n/\varepsilon})$):** Choosing $V = F^\top/\sqrt{k}$ for $k = \lceil n\varepsilon \rceil$ rows of $H_n$ satisfies $\|v_j\|_2 = 1$ exactly; combining $|\langle F-B, F\rangle| = \sqrt{k}|\mathrm{tr}((F-B)V)| \le k\|(F-B)V\|_F$ with $|\langle B, F\rangle| \le \|B\|_{\rm nuc}\|F\|_{\rm op} \le n\sqrt{k}\,G_{\rm unif}(B)$ yields the exact inequality on line 137.
- **Affine-mean lower bound ($R_* \ge \Omega(\min(n, \sqrt{n}/\varepsilon))$):** Any arbitrary shift $a$ cancels in $\mu(X_{-j},1) - \mu(X_{-j},0) = B_{:j}$ AND in $e_i(x^+) - e_i(x^-) = \|(H-B)_{i:}\|_1 \le 2R_*$. Verified over 50 random $B$ on $H_4$ (Attack Suite 3C).
- **Peeling nonlinear upper bound:** Every step of the $N=2k$ composition ($\eta \le 0.041 \ll 1$, KL bound $\eta(e^\eta-1) \le 2\eta^2$ via symmetric divergence, Hoeffding tilted-variance bound $\eta^2$ on $[-\eta,\eta]$, total loss $\le 0.15\varepsilon \le \varepsilon$ w.p. $\ge 1-\delta$) holds with generous slack. Empirical verification on $H_8$ (10,000 trials, Attack Suite 3A) yielded max privacy loss $0.0323 \ll \varepsilon = 0.3536$ ($P(L>\varepsilon) = 0$). Empirical $R_\infty$ on $H_{16}$ ($10.15$) and $H_{64}$ ($37.81$) tracks $\sqrt{n/\varepsilon}$ closely and sits far below the analytic upper bound (Attack Suite 3B).

### Section 5: Universal Finite Recursive Criterion (Theorem 3)
- **Exactness & computability:** Soundness, completeness, infimum attainment (finitely many half-distances $\implies$ cliques stabilize at $r^* + \eta$ for small $\eta > 0$), Fourier–Motzkin elimination over rational data and rational $a = e^\varepsilon$, and polar/dual obstruction all hold verbatim.
- **Moment version:** Factor-2 rounding bound verified; Attack Suite 4C confirms factor 2 is asymptotically sharp (e.g., unit vectors $\{e_1, \dots, e_d\}$ at $\varepsilon=\delta=0$ have $R_{\rm true} = 1/2$ vs. $R_{\rm rep} \to 1$).
- **Adaptive vs. oblivious gap:** Attack Suite 4A constructs a 4-stream, 2-step forced-correlation game ($a=2, \delta=0, r=0.5$) where criterion (3) is feasible at $\beta = 0.40$ while the adaptive LP is infeasible until $\beta = 0.50$ (gap $= 0.10$), verifying both that (3) is strictly oblivious and that the adaptive LP captures adaptive adversaries. Stateful real-valued telescoping verified in Attack Suite 4B (max diff $0.0053$ over 60k trials). See **P1-3** for missing proof details.
- **Anonymous $2T$ adaptive reduction (line 183):** Attack Suite 4D performs exact enumeration over all $4!=24$ permutations for an adversarial $T=2$ adaptive pair strategy with cross-world item reuse on universe size $6 > 2T = 4$: World-0 and World-1 marginal transcript laws match the lazy-injection wrapper to $5.55 \times 10^{-17}$.

### Section 6: Turnstile Bounds, Theorem 4 & Theorem 5
- **Preliminary rates:** $b$-truncation bias $\le T/b$, level squared sensitivity $\le 4b$ via $\ell_\infty \cdot \ell_1 \le 2 \cdot 2b$, adaptive privacy (modulo **P1-2**), strict-turnstile Hadamard event lower bound $\Omega(T^{1/4})$, item-level fingerprinting lower bound $\Omega(T^{1/3})$ (with worst-case accuracy ensuring $|g(p)-np|\le 2n/100$ pointwise in $p$), and pure-DP $\widetilde{\Theta}(\sqrt{T})$ bounds are all valid.
- **Theorem 4 (all-secant barrier):** Checked telescoping identity for all $(c_t, d_t) \in \mathbb{Z}^2$, run count $\le \sum_{u,t}|d_t-d_{t-1}| \le k$, $\sum_{\rm runs} r \le k^2$, light triangle-inequality bound $\sqrt{2(L+1)(h+1)}$, heavy disjointness (no coordinate repetition), and promotion-order prefix consistency. Attack Suite 5A stress-tested $T=40, U=6$ with rapid sign oscillations, deep negative counts, total sign-flip substitutions, and diverging continuations promoting disjoint heavy items: exact reconstruction to $6.9\times 10^{-18}$ ($1[c>0]$) and $1.4\times 10^{-17}$ ($1[c\ne 0]$), $\|r(y)\|_2 \le 0.152 \le 1$, exact prefix-by-prefix identity of left rows and Gram matrices $C_x$ across diverging continuations. Consequence for all-distance PSD relaxations ($\sup_{k\ge 1} k^2 h_k / 4 < \infty$) and the common-moment $\Omega(\sqrt{T})$ single-item construction (line 230) both verified.
- **Theorem 5 (nearly affine barrier):** Checked all algebra and verified in Attack Suite 5B on a nonlinear Lipschitz trajectory over $\{0,1\}^5 \to \mathbb{R}^{25}$ with irregular checkpoint subset $S$ ($G_{\rm unif}(A_S) = 1.0624 \le 7.9005$).

---

## 4. Live Literature Audit (Section 8)

All 19 arXiv links in Section 8 were live-verified via web search on 2026-12-16:

| arXiv ID | Cited Authors / Topic in `SOLUTION.md` | Live Verification Result |
| :--- | :--- | :--- |
| `1212.0297` | Nikolov, Talwar, Zhang (histograms, MSE, sparse regression) | **VERIFIED** (*The Geometry of Differential Privacy: The Sparse and Approximate Cases*) |
| `1408.1376` | Matoušek, Nikolov, Talwar ($\gamma_2$ vs $\mathrm{herdisc}$) | **VERIFIED** (*Factorization Norms and Hereditary Discrepancy*) |
| `1911.08339` | Edmonds, Nikolov, Ullman (central vs local factorization) | **VERIFIED** (*The Power of Factorization Mechanisms in Local and Central DP*) |
| `2112.00828` | Jain, Raskhodnikova, Sivakumar, Smith (batch vs continual gaps) | **VERIFIED** (*The Price of Differential Privacy under Continual Observation*) |
| `2202.08312` | Denisov, McMahan, Rush, Smith, Thakurta (adaptive matrix mech.) | **VERIFIED** (*Improved DP for SGD via Optimal Private Linear Operators on Adaptive Streams*) |
| `2211.05006` | Henzinger, Upadhyay, Upadhyay (continual counting, $\gamma_F$) | **VERIFIED** (*Almost Tight Error Bounds on Differentially Private Continual Counting*) |
| `2306.06723` | Jain, Kalemaj, Raskhodnikova, Sivakumar, Smith (turnstile distinct) | **VERIFIED** (*Counting Distinct Elements in the Turnstile Model with DP under Continual Observation*) |
| `2406.02140` | Liu, Upadhyay, Zou (matrix optimality in $\ell_p^p$, $p\ge 2$) | **VERIFIED** (*Optimality of Matrix Mechanism on $\ell_p^p$-metric*) |
| `2408.11637` | Henzinger, Sricharan, Steiner (total flippancy, item vs event) | **VERIFIED** (*Private Counting of Distinct Elements in the Turnstile Model and Extensions*) |
| `2504.04398` | Henzinger, Kalinin, Upadhyay (binned group algebra) | **VERIFIED** (*Binned Group Algebra Factorization for DP Continual Counting*) |
| `2505.23682` | Cummings et al. (sublinear space turnstile distinct) | **VERIFIED** (*DP Space-Efficient Algorithms for Counting Distinct Elements in the Turnstile Model*) |
| `2509.14334` | Henzinger, Kalinin, Upadhyay (normalized square root, $(\log n)/\pi$) | **VERIFIED** (*Normalized Square Root: Sharper Matrix Factorization Bounds for DP Continual Counting*) |
| `2602.10360` | Aamand, Chen, Silwal (multiplicative + additive turnstile error) | **VERIFIED** (*Skirting Additive Error Barriers for Private Turnstile Streams*) |
| `2603.11029` | Bun, Gaboardi, Wagaman (oblivious vs adaptive continual DP) | **VERIFIED** (*Separating Oblivious and Adaptive DP under Continual Observation*) |
| `2607.00876` | Bairaktari, Dahl, Larsen (binary tree optimality for max error) | **VERIFIED** (*The Binary Tree Mechanism is Optimal for DP Continual Counting*) |
| `2607.08963` | Arkhipov, Kalinin (pure-DP continual counting constants) | **VERIFIED** (*Improved Error Bounds for Pure DP Continual Counting via Matrix Factorization*) |
| `2609.17650` | Harrison, Leeman (tight counting lower bounds across regimes) | **VERIFIED** (*Tight Lower Bounds for Differentially Private Continual Counting*) |
| `2611.05602` | Nikolov, Tang (adaptive incoming linear queries, online fact.) | **VERIFIED** (*Private Online Release of Adaptive Linear Queries*) |
| `2611.39725` | Cohen et al. (continual DP vs retroactivity) | **VERIFIED** (*Continual Differential Privacy versus Retroactivity*) |

Zero fabricated citations and zero misquoted theorems. See **P1-4** for the missing landmark references (`2202.11205`, `2012.03817`, DNPR 2010, Steinke–Ullman `1501.06095`) and inline attribution needed in Section 6.

---

## 5. Final Recommendation

**Verdict: `MINOR REVISION`.** The manuscript is mathematically solid, original in its unifying synthesis and its new barriers (Theorems 2, 3, 4, 5 and the affine-mean $n^{1/4}$ separation), and unusually honest about its remaining gap. Addressing **P1-1 through P1-4** (and optionally **P2-1 through P2-5**) will make the paper publication-ready for a top theory venue (COLT/STOC/FOCS).
