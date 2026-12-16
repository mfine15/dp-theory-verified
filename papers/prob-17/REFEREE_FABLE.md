# Referee Report — Open Problem #17 claimed solution (`SOLUTION.md`, `verify.py`)

**Referee:** Fable (hostile crypto / theoretical-DP referee, CRYPTO/STOC/FOCS standard)
**Date:** 2026-12-15
**Primary source checked against:** Haitner–Mazor–Silbak–Tsfadia–Yan, *Computationally Differentially Private Inner-Product Protocols Imply Oblivious Transfer*, arXiv:2502.15629 **v2 (7 Jul 2025)**, CRYPTO 2025 Part IV, LNCS, pp. 174–206. Full text re-read: Defs 4.10–4.13, Lemma 4.14, Thms 4.18/4.19, §5 (Thm 5.1, Lemma 5.2, Thm 5.3, Claim 5.7), §6 (Protocol 6.1, Claim 6.2, §6.1 Eqs. (9)–(15), Lemma 6.3, Alg. 6.4, §6.2, Fact 6.7, Eq. (20), Alg. 6.8), App. A, App. C.2 (Lemma C.4, Fact C.5, Alg. C.7, Eqs. (26)–(32)).

---

## Verdict: **MINOR REVISION** (as a *tightening note*, not as a solution to Open Problem #17)

- **Theorems 1 and 2 are correct.** I audited every line of the Theorem 1 proof and every interface point where Theorem 1 is plugged into HMSTY25's Lemma 5.2 / Algorithm 6.4 pipeline. The exponent improvement $n^{1/6}\to n^{1/4}$ (log-free, uniform) is genuine.
- **Theorem 3A is correct** (one wrong intermediate identity; conclusion unaffected). **Theorem 3B is correct** modulo one missing independence hypothesis and some over-claiming in the wording.
- **One headline claim is FALSE/UNSUPPORTED:** Executive Summary item 3, the Before/After row "Black-box separation from KA", and §3(1) rely on arXiv:2304.07239 (Arora–Chung–Li–Tan, *Separating Key Agreement and Computational Differential Privacy*). That paper was **withdrawn** (v3, 29 Aug 2023). The authors' own arXiv comment: *"A key step … is missing and not yet shown … Thus the final conclusion that key agreement is black-box insufficient for CDP is not yet proven."* Every statement of the form "KA alone cannot reach any point inside $[n^{1/4}, o_\varepsilon(\sqrt n))$" must be deleted. Whether KA suffices anywhere in $[n^{1/4},\sqrt n)$ remains open, exactly as HMSTY25 §1.2 says.
- **The self-assigned verdict "PROVED (Major Partial / Tighter Bound)" and the title "Exact Cryptographic Complexity …" overstate.** The open problem (close the gap to $o_\varepsilon(\sqrt n)$) is **not** solved; the gap narrows from exponent width $1/3$ to $1/4$. Theorem 3B is a barrier for *one protocol family on one channel*, and that channel trivially yields OT by other means (the solution admits this in §3), so it is not evidence about the true threshold.

Required revisions are deletions/rewordings and two one-line hypothesis fixes; no new proofs are needed. Hence MINOR, not MAJOR.

---

## Theorem-by-theorem soundness table

| Item | Status | Notes |
|---|---|---|
| **Thm 1** (randomized-threshold predictor; replaces Lemma 6.3) | **HOLDS** | Line-by-line verified (details below). Constants $4/\sqrt n + 1/(2n^2)$ check exactly. $O(\gamma^{-2}\log n)$ oracle calls, uniform PPT. |
| **Thm 2** ($O_\varepsilon(n^{1/4})$ CDP-IP $\Rightarrow$ OT) | **HOLDS** (conditional on HMSTY25 §§4–6, App. B, which I re-read for interface compatibility but did not re-derive) | Drop-in replacement of Lemma 6.3; all hypotheses of Thm 1 are satisfied by HMSTY25's $(Z,W,R,I,F)$; arithmetic with $c=1/20000$, $n\ge 10^6$ verified; §6.2 (Bob's security) untouched since still $k=o(n)$; AWEC parameters $(0.001,0.001,0.001)$ unchanged so the AWEC→WEC→OT compiler is unchanged. |
| **Thm 3A** (tightness of Thm 1 at $\gamma=\Theta(\varepsilon/\sqrt n)$) | **HOLDS** (minor bug in proof text) | Claimed identity $\langle W_R, Y^{(I)}_R\rangle=|R|-2+S$ is false; correct value is $|R|-2+S-2\eta_I Y_I$. Since $S-2\eta_IY_I\stackrel{d}{=}S$ (symmetric Laplace), the advantage formula $\tfrac12\Pr[-1\le S<1]$ is still right. Elementary; tight only "up to constants for $\varepsilon=O(1)$" ($e^{\varepsilon}$ vs $\varepsilon$ dependence not matched). |
| **Thm 3B** ($n^{1/4}$ barrier for single-call perturbed-reveal AWEC) | **HOLDS with a missing hypothesis** | Needs $R$ independent of $(Y,\eta)$ (equivalently, $R$ a function of $X$ and fresh coins only), not merely "independent of $Y$"; otherwise "$\eta$ independent of $\widehat Y_{-R}$" fails. Satisfied by Protocol 6.1. Hypergeometric identity, Chebyshev constants, $\beta$-cancellation all verified. Wording "cannot realize a non-trivial AWEC" should read "fails every constant target $(\alpha,p,q)$ with $p+q<1$"; see §Bugs. |
| §3(1) "KA cannot fill $[n^{1/4},\sqrt n)$" via arXiv:2304.07239 | **FALSE / UNSUPPORTED** | Cited paper withdrawn by its authors as unproven. Delete. |
| §3(2) IT dichotomy remark (Wolf–Wullschleger/Kilian) | Plausible folklore, **not load-bearing** | Stated without precise definition of "trivial"; IT-OT completeness w/ unbounded computation says nothing about efficient black-box reductions. Keep only as an informal remark. |
| `verify.py` | Runs; exit 0; 2.8 s | Consistency harness, not a proof check (see below). |

---

## Line-by-line audit of Theorem 1 (the critical step)

Notation as in SOLUTION.md. $(Z,W)$ arbitrary; $R\leftarrow\{0,1\}^n$, $I\leftarrow[n]$ independent of each other and of $(Z,W)$; $F$ randomized, $|\mathbb E[F(R,Z_R,W)-F(R,Z^{(I)}_R,W)]|\ge\gamma$.

1. **Parseval / Step 1.** For fixed $(z,w)$, $g(r)=\mathbb E_F[F(r,z_r,w)]\in[0,1]$. With $\chi_{\{i\}}(r)=2r_i-1$: $\hat g(\{i\})=\tfrac12\mathbb E[g\mid R_i{=}1]-\tfrac12\mathbb E[g\mid R_i{=}0]=\tfrac12(\mu^{z_i}_{i,z,w}-\mu^*_{i,z,w})$ — correct, because $z^{z_i}=z$ so $\mu^{z_i}$ is exactly $\mathbb E[g\mid R_i=1]$. $\sum_i\hat g(\{i\})^2\le\sum_{S\ne\emptyset}\hat g(S)^2=\mathrm{Var}(g)\le\tfrac14$ (Popoviciu). Hence $\mathbb E_i[\Delta_i^2]=\tfrac4n\sum_i\hat g(\{i\})^2\le\tfrac1n$ **for every fixed $(z,w)$**. The only randomness is Alice's fresh uniform $R$; the conditional law of $Z$ given $W$ (i.e., of $Y$ given the transcript) is irrelevant. Averaging over $(Z,W)$ uses only that $I$ is independent of $(Z,W)$, which is a hypothesis. Cauchy–Schwarz gives (1). ✔
   *Remark:* this is exactly the quantity HMSTY25 bound by Markov in Lemma C.4 ($\Pr_i[\Delta_i\ge\alpha]\le 2/(n\alpha^2)$); the solution replaces a tail bound with a first-moment bound, which is where the $\gamma$-independence comes from.
2. **Step 2.** Conditioning on $R_I$ (uniform, independent of $(I,Z,W)$): on $R_I=0$, $Z_R=Z^{(I)}_R$; on $R_I=1$, $R$ is uniform on $\{r_i=1\}$ so the difference is $\mu^{Z_I}-\mu^{-Z_I}$. Hence $\gamma\le\tfrac12\mathbb E[D]$. ✔ (Also forces $\gamma\le 1/2$, consistent with the statement.)
3. **Step 3 (Hoeffding).** Each $\tilde\mu^x$ is a mean of $s$ i.i.d. $\{0,1\}$ variables with mean $\mu^x_t$ (fresh $r$'s and fresh $F$-coins). $2e^{-2s(u/8)^2}=2e^{-su^2/32}\le 2/(24n^2)$ with $s\ge 32\ln(24n^2)/u^2$; union over 3 estimates gives $1/(4n^2)$. ✔ $s$ is a function of $u$, sampled before the $r$'s. ✔ Since $u\ge\gamma$ when Step 3 runs, $s\le\lceil 32\gamma^{-2}\ln(24n^2)\rceil$. ✔
4. **Step 4 (false guess).** Output $-z_i$ requires $|\tilde\mu^{z_i}-\tilde\mu^*|>u/2$; under $E_{t,u}$ this forces $\Delta(t)>u/4$. $\#\{j: j/M<4\Delta\}\le 4\Delta M+1$, and $1/M=1/(4n^2)$, so $\Pr[\text{output }-z_i]\le 4\Delta(t)+\tfrac1{4n^2}+\tfrac1{4n^2}$. Expectation + (1) ⇒ Item 1. ✔
5. **Step 5 (correct guess).** For $u\in(a,b)$, $a=\max(\gamma,4\Delta)$, $b=D$: $|\tilde\mu^{z_i}-\tilde\mu^*|<u/4+u/4$ and $|\tilde\mu^{-z_i}-\tilde\mu^*|\ge (D-\Delta)-u/4>u/2$. ✔ Integers strictly in $(aM,bM)$ number $\ge (b-a)M-1$ and all lie in $\{0,\dots,M-1\}$ since $b\le1$, $a\ge0$. ✔ $a\le\gamma+4\Delta$. Bound is trivially true when negative. Expectation + (1),(2) ⇒ Item 2. ✔

**Answers to the specific CRITICAL CHECK questions:**
- *Does $U\leftarrow$ Uniform change correlation/independence conditions?* No. $U$ is internal fresh randomness of $\mathsf G$; the hypothesis on $(Z,W,R,I,F)$ is literally HMSTY25's Lemma 6.3 hypothesis, unchanged.
- *Do finite samples break the $O(1/\sqrt n)$ bound when $M$ is large?* No. $M=4n^2$ only sets the grid resolution (cost: $O(\log n)$ random bits, additive $1/(4n^2)$); the sample count $s$ depends on $u\ge\gamma$, not on $M$.
- *Does $p+q<1-\Omega(\gamma)$ vs. $p,q<1/2$ matter for AWEC→OT?* Not for Theorem 2: the AWEC parameters are still $(\ell,0.001,0.001,0.001)$ exactly as in HMSTY25 Lemma 5.2; only the admissible $k$ (hence $\ell$) changes. Lemma 4.14 holds for every $\ell>0$ and Wullschleger's $44(\alpha'+p')=0.132\le 1-q'=0.478$ is unchanged.
- *Does Parseval hold under the actual conditional law of $Y$ given $T$?* Yes — it is a statement for each fixed $(z,w)$ with randomness only over Alice's fresh $R$ (see 1).

## Interface audit of Theorem 2 against HMSTY25

- Hybrid Eqs. (9)–(11): $Z=\widetilde Y^{J-1}$, $I=I_J$, $W=(X,U)$, $F(r,z_r,w)=\mathsf A(w,\mathbf 1-r,z_r)$. $I_J$ is uniform and independent of $(J,I_1,\dots,I_{J-1},\widetilde Y_{I_{<J}},X,U,Y,R)$, hence of $(Z,W,R)$. ✔ Advantage $>1/(2000k)=\gamma\le 1/2$. ✔
- Algorithm 6.4 with Step 3 replaced by $\mathsf G_{\gamma,n}$: simulation of $(Z_{-i},W)$ given $(i,Y_{-i},X,U)$ is identical to HMSTY25's. ✔
- Collision event $B$: $\Pr[\neg B]\le\mathbb E_j[(j-1)/n]=(k-1)/(2n)<k/(2n)$. ✔ The union-bound replacement for HMSTY25's Eq. (14) ("$\ge 0.9\cdot$") is a legitimate rigor tightening (HMSTY25's step implicitly needs independence of $\{Y_I^*=Z_I\}$ and $B$); it does not indicate an error in HMSTY25's result.
- Arithmetic with $k\le e^{-\varepsilon}\sqrt n/20000$, $n\ge10^6$: lower $\ge(10e^\varepsilon-4.01)/\sqrt n\ge 5.99e^\varepsilon/\sqrt n$; upper $\le e^\varepsilon(4.000025+\cdot)/\sqrt n+1/(3000\sqrt n)<4.02e^\varepsilon/\sqrt n$. ✔ Contradiction with Prop. 4.4 / 4.5 (per-$i$ bound averaged over $i$). ✔
- $\ell$-bound: $\lfloor e^{\lambda_1\varepsilon}\lambda_2\ell^2\rfloor\le e^{-\varepsilon}\sqrt n/20000\Leftarrow\ell\le e^{-(\lambda_1+1)\varepsilon/2}(20000\lambda_2)^{-1/2}n^{1/4}$. ✔
- §6.2 (Bob's security) requires only $k=o(n)$, $|H|=\lceil k/4\rceil$ w.h.p., and Eq. (20): all unaffected by raising $k$ from $n^{1/3}$ to $\sqrt n$. ✔ Running time: $O(k^2\log n)=O(n\log n)$ oracle calls. ✔

## Audit of Theorem 3B

- Channel: $U_1=Y+\mathrm{Lap}(4/\varepsilon)^{\otimes n}$ is $(\varepsilon/2,0)$-DP in $Y$ ($\ell_1$-sensitivity 2); $z=\langle X,Y\rangle+\mathrm{Lap}(\ell')$ with $\ell'\ge4/\varepsilon$ is $(\varepsilon/2,0)$-DP in $Y$ and in $X$; composition ⇒ $(\varepsilon,0)$; $\Pr[|e|>\ell]=e^{-\ln1000}=0.001$. ✔
- Alice's detector: given $(R,\widehat Y)$ — independent of $\eta$ **iff $R$ is independent of $\eta$** (missing hypothesis) — $\sum_{-R}\eta_i\widehat Y_i$ is a sum of $m$ symmetric $\mathrm{Lap}(4/\varepsilon)$, variance $32m/\varepsilon^2$; Chebyshev at $\tau=K\sqrt m/\varepsilon$ gives $32/K^2=\eta/4$. (4) ✔
- Bob's predictor: $X_{-R}$ enters Bob's view only through $W=\langle X_{-R},Y_{-R}\rangle$ (via $z=W+e$), so conditioned on $(Y,R,X_R,W,e,\text{coins})$ the vector $P=(X_iY_i)_{i\in-R}$ is uniform on $\{\sum v=W\}$ and $\sum_{i\in S}P_i=2H-d_H$, $H\sim\mathrm{HG}(m,\tfrac{m+W}2,d_H)$. Mean $d_HW/m$, variance $4d_H\frac{(m+W)(m-W)}{4m^2}\frac{m-d_H}{m-1}\le d_H$. ✔ Chebyshev with $(999\ell)^2\ge16\tau/\eta$ ⇐ $\ell\ge\tfrac1{999}\sqrt{16K/\eta}\,n^{1/4}/\sqrt\varepsilon$. ✔ $|1-2d_H/m|\le1$. ✔ (5) ✔; $p+q\ge1-\eta$. ✔
- For $\eta<0.004$ the rescaling $\ell'=\ell/\ln(4/\eta)$ also changes the privacy precondition to $\ell\ge4\ln(4/\eta)/\varepsilon$ (unstated).
- **Interpretation.** $p+q\ge1-\eta$ does *not* by itself make a channel trivial (e.g. $p=0,q=1-\beta$ is an erasure channel with erasure rate $\beta/2$, OT-complete). It does contradict Wullschleger's sufficient condition with $\alpha=0.001$ only for $\eta<0.044$. Because $\eta$ is arbitrary (with $\ell\ge C_\eta n^{1/4}/\sqrt\varepsilon$, $C_\eta\propto\eta^{-3/4}$), the correct statement is: *for every fixed constant target $(\alpha,p,q)$ with $p+q<1$ — in particular HMSTY25's $(0.001,0.001,0.001)$ — every single-call perturbed-reveal protocol fails on $C_{\mathrm{priv,asym}}(\ell)$ once $\ell\ge C\,n^{1/4}/\sqrt\varepsilon$.* Replace "cannot realize a non-trivial AWEC" accordingly.
- **Significance.** The barrier channel hands Alice a private noisy copy of $Y$; $(Y,U_1)$ is itself a noisy channel that yields OT directly. So 3B shows Protocol 6.1 (not the problem) is stuck at $n^{1/4}$. It matches Theorem 2 only for $\varepsilon=O(1)$ ($e^{-c\varepsilon}n^{1/4}$ vs $n^{1/4}/\sqrt\varepsilon$).

---

## Exact bugs, counterexamples, missing hypotheses

1. **[Must fix — false claim]** Executive Summary item 3; Before/After table row "Black-box separation from KA … (Arora–Chung–Li–Tan '23) … Synthesized with our $n^{1/4}$ barrier"; §3(1). arXiv:2304.07239 is **withdrawn** (v3, 29 Aug 2023; author comment quoted above). No black-box separation of CDP inner product from KA is known. Delete all consequences ("KA alone cannot reach any point inside $[n^{1/4},o_\varepsilon(\sqrt n))$", "strong evidence that all $o_\varepsilon(\sqrt n)$ protocols imply OT").
2. **[Must fix — missing hypothesis, Thm 3B]** "Alice samples $R$ from any distribution independent of $Y$" → "independent of $(Y,\eta)$", i.e., computed from $X$ and fresh coins only. Otherwise the independence of $\eta$ from $\widehat Y_{-R}$ used in item 1 of the proof fails.
3. **[Fix — wrong identity, Thm 3A]** $\langle W_R,Y^{(I)}_R\rangle=|R|-2+S-2\eta_IY_I$, not $|R|-2+S$. Add "which is equidistributed with $|R|-2+S$ by symmetry of Laplace".
4. **[Fix — overclaim, Thm 3B]** "no protocol in this class can realize a non-trivial AWEC" → "fails every constant-parameter AWEC target with $p+q<1$" (see Interpretation). Also state that the barrier channel yields OT trivially, up front, not only in §3.
5. **[Fix — labeling]** Verdict "PROVED (Major Partial)" and title "Exact Cryptographic Complexity" → "Improved bound $n^{1/6}\to n^{1/4}$; problem remains open." Table row "tight at $\Theta(\varepsilon/\sqrt n)$" → "tight up to constants for $\varepsilon=O(1)$".
6. **[Nit]** Thm 3B "$\ell\ge 4\ln1000/\varepsilon$" precondition must be updated when $\eta<0.004$ (item above). "Realizable via OT" needs a discretized Laplace to be a PPT protocol (standard; one sentence).
7. **[Nit]** HMSTY25 writes $k=\lfloor\cdot\rfloor$ in Protocol 6.1 and $\lceil\cdot\rceil$ in §6.1; the solution's $\lfloor\cdot\rfloor$ is fine.

No counterexample to Theorems 1–3 was found; none is expected, since the proofs are complete.

---

## `verify.py` assessment

Ran `python3 -I verify.py`: all 6 suites pass, exit code 0, 2.8 s wall time. Nature of each test:
- **Test 1** (Parseval on $n=12$, Markov tightness constant $2/\pi$): genuine but trivial mathematical facts.
- **Test 2** ("CRYPTO'25 vs Thm 1" at $n=10^8$): evaluates *formulas* on synthetic $(D,\Delta)$ distributions; the "CRYPTO'25 fixed hit_lb/err_ub" is a stylized stand-in ($\Pr[D\ge\gamma/2]-\Pr[\Delta\ge\gamma/4]$), not HMSTY25's actual bound. It does not run any algorithm.
- **Test 3**: simulates the Step-4 decision rule with Binomial (Hoeffding) estimation noise on synthetic $\mu$'s. Genuine but synthetic; cannot detect a logical gap in the reduction.
- **Test 4**: simulates 3B's attackers for Protocol-6.1-style $d_H$ sweeps. Genuine; confirms $\min(p+q)\approx1$.
- **Test 5**: LCLT constant $1/(2\sqrt{2\pi})$ for Laplace sums. Genuine.
- **Test 6**: prints a table. Not a test.

None of the suites runs the Theorem 1 predictor on an actual $(Z,W,F)$ instance. I did so independently (script in my scratchpad): $n=2500$, $W=Z_S$ for a random half-size $S$, $F=\mathrm{consistency}(R\cap S)\cdot\mathrm{Maj}(R_{1..100})$ (so $\Delta\approx0.08$ on 100 coordinates, measured hypothesis advantage $0.135\ge\gamma=0.12$), 400 trials of $\mathsf G_{\gamma,n}$ exactly as specified: empirical hit $=0.3975$ (bound $\ge0.0400$), empirical err $=0.0000$ (bound $\le0.0800$). Consistent with Theorem 1. `verify.py` is a useful consistency harness; it is not evidence of correctness beyond the hand proof.

---

## Novelty assessment

- **Does CRYPTO 2025 stop at $n^{1/6}$ at Lemma 6.3?** Yes. Verified in the text: Lemma 6.3 gives error $O(1/(\gamma^2n))$ and hit $\Omega(\gamma)-O(1/(\gamma^2n))$ via Lemma C.4 (Markov on exactly the degree-1 Fourier weight); §2.2 Eq. (2) and §6.1 derive $k\le c(e^{-\varepsilon}n)^{1/3}$, $c_1=\lambda_1/2+1/6$; Thms 5.1/5.3 state $\ell\le e^{-c_1\varepsilon}c_2 n^{1/6}$; §1.2 says the range between $n^{1/6}$ and $\sqrt n$ is open. The diagnosis in SOLUTION.md §1.2 is accurate.
- **Was $n^{1/4}$ already achieved?** No follow-up improving the exponent was found (web search, standard + extended, through Dec 2026; arXiv v2 of 2502.15629 is the latest version). Absence of search hits is not proof; the authors' pages / IACR ePrint should be checked before any public claim.
- **Technical novelty is modest but real.** The two ingredients are textbook: (i) total degree-1 Fourier weight $\le\mathrm{Var}$ (Parseval), already implicit in HMSTY25's Lemma C.4/Fact C.5; (ii) the randomized-threshold trick $\Pr_U[U<x]=x$ to convert a tail bound into a first-moment bound. Their combination removes the Markov loss in Lemma 6.3 and polynomially improves a published CRYPTO 2025 bound with no change to the protocol or compiler. This is a publishable *short note / remark* (e.g. an ePrint note or a comment to the authors), not a resolution of the open problem.
- **Theorem 3B** is new as far as I can tell, but its scope (one protocol family, one channel that is OT-complete by other means) makes it a "this proof strategy is exhausted" statement rather than a complexity-theoretic barrier.

---

## Summary for the editor

Accept the mathematics of Theorems 1–3 after the listed corrections; require removal of the withdrawn-paper-based "landscape" claims and honest relabeling. The contribution is: *HMSTY25's Lemma 6.3 can be replaced by a randomized-threshold predictor with $\gamma$-independent error $4/\sqrt n$, pushing their OT theorem from $O_\varepsilon(n^{1/6})$ to $O_\varepsilon(n^{1/4})$, and this is the best their Protocol 6.1 can do.* Open Problem #17 remains open on $[n^{1/4}, o_\varepsilon(\sqrt n))$.
