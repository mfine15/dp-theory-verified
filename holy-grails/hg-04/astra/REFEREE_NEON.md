# Hostile Independent Referee Report (`gemini-4-neon`)

**Target Manuscript:**
- [SOLUTION.md](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-04/astra/SOLUTION.md)
- [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-04/astra/verify.py)

**Audit Date:** 16 December 2026  
**Overall Verdict:** **`MINOR REVISION`** *(Core theorems, KL-contraction machinery, adaptive forced-tree bounds, and Section 7 multi-scale signed prediction are mathematically sound and free of circularity; two minor specification edge cases—high-precision dyadic $p_0$ threshold-interval coin budget and on-demand row stopping—plus one scope note on Bob-only output $z$ require brief, mechanical fixes before camera-ready acceptance.)*

---

## 1. Executive Summary

This manuscript establishes a restricted black-box barrier at every fixed accuracy exponent $1/4 + g$ ($0 < g < 1/4$) against universal compilers from two-party pure-$\varepsilon$-DP uniform inner-product channels (both sign and bit variants) to Oblivious Transfer (OT) or Approximate Weak Erasure Channels (AWEC). It dramatically generalizes the single-call, non-adaptive, truthful-delivery, prescribed-linear-output barrier in Appendix B of Paper 2 ([prob17_book.tex](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob17_book.tex)) to:

1. **Polynomially many ($t = \mathrm{poly}(n)$) independent channel calls** with **arbitrary joint nonlinear outputs** $F$ (covering direct random/chosen-message OT without amplification assumptions);
2. **Adaptive public decision-tree coordinate reveals** arbitrarily interleaved with up to $s = O(n^a)$ extra Alice bits ($s_0 = O(n^{a_0})$ before the last coordinate op), up to $b$ extra Bob bits ($2^b = O(n^\beta)$), noisy branch-0 delivery ($n p_0 + h = O(\sqrt{n})$), whenever $3(a+\beta)+a_0 < 4g$ (or $a+\beta < 2g$ when honest Alice ignores $U$);
3. **Estimate-dependent branch-0 Bob feedback** for direct bit OT (Section 7), removing the branch-0 $z$-independence restriction for any constant $b \ge 0$ (with $a < g/(2^b+1)$) and nonuniformly for $2^b \le (\log_2 n)^{1-\xi}$, $s = O((\log n)^A)$.

I audited every lemma, constant, conditioning step, adaptive tree argument, privacy proof, and asymptotic bound line-by-line, ran [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-04/astra/verify.py), and wrote two independent adversarial verification suites (`/tmp/adversarial_audit.py` and `/tmp/adversarial_end2end.py`) attempting to break the KL contraction, slice bounds, adaptive forced-tree identities, finite pure-DP ratios, and Section 7 signed-prediction inequality.

**The core mathematics holds up completely.** Most importantly, there is **no circularity** (avoiding the classic pitfall of assuming adaptively conditioned views remain unbiased slices, as in Paper 2's Round-1 Theorem 3B): slice sub-Gaussianity is applied *strictly* to the unconditioned reference $P_{V,\tau}$, while arbitrary adaptive correlation between $(X, U, \omega_A)$ induced by extra Alice bits and the output $F$ is absorbed cleanly via KL contraction ($\theta$) and the forced-tree KL budget $\mathbb{E}_{V,\tau} D(Q_{V,\tau} \| P_{V,\tau}) \le s \ln 2$.

---

## 2. Line-by-Line Technical Audit

### Section 1 (Model & Theorem Statement)
- **Syntactic public-tree model:** Requiring node types/addresses to be functions of public history, counting private scheduling bits inside $(s_0, s, b)$, and enforcing syntactic bounds on forced bit histories are cleanly specified and transparently scoped (lines 21–27, 166, 212).
- **Consequences & quantifiers:** Random OT, chosen-message OT with independent fair inputs, and AWEC consequences follow directly from (1). Quantifiers (two fixed channels depending only on exponents; uniform vs. nonuniform compilers) are stated with unusual care (lines 45, 210).
- **Minor Finding #2 (On-demand fresh rows):** Line 19 states *"Sampling in advance also covers starting successive fresh rows on demand up to a public polynomial cap,"* while line 27 requires *"At each leaf, at most $h$ positions per row have neither coordinate revealed."* If an adaptive compiler stops early after $t'(\tau) < t$ rows, unstarted rows $r > t'(\tau)$ have $n > h$ unrevealed positions; running kernel $K$ on all $t$ pre-sampled rows would violate $D_* = D_0 + J + h$ on unstarted rows. See Section 5 below for the trivial one-sentence fix.

### Section 2 (Two Private Oracles & Finite Implementation)
- **Accuracy:** Broad tail $\Pr[|E_{\rm broad}| \ge r] \le 2 e^{-\lambda r^2}$ via half-line shift is exact; at $r = \lfloor L/2 \rfloor + 1 > L/2$ and $H = \lfloor L^2/128 \rfloor$ ($\lambda \ge 1/(2H) \ge 64/L^2$), $2 e^{-\lambda r^2} < 2 e^{-16} \approx 2.25 \times 10^{-7} \ll 0.001$ (covers both sign and bit inner products). Narrow Hoeffding gives $2 e^{-L^2/(2M)} = o(1)$.
- **Exact pure $\varepsilon$-DP:** Checked both interior and tail/boundary regimes:
  - Since $0 < g < 1/4$, $H = \Theta(n^{1/2+2g}) = o(n)$, so for any fixed $c > 0$, $[-cH, cH] \subsetneq [-n, n]$ for all large $n$, placing truncation at $\pm n$ deep in the tail ($e^{-\Omega(n^{3/2-2g})}$).
  - Outside $[-cM, cM]$ (narrow) and $[-cH, cH]$ (broad), masses are $e^{-\Omega_\varepsilon(\sqrt{n})}$ and $e^{-\Omega_\varepsilon(n^{1/2+2g})}$, both dominated by the uniform floor $\frac{2^{-\lceil n^{1/4} \rceil}}{5n+1}$ by a super-polynomial factor.
  - Flooring to multiples of $2^{-n^2}$ and distributing at most $5n$ leftover units alters each entry by at most $5n \cdot 2^{-n^2} = o(\text{floor})$, preserving adjacent likelihood ratios $\le e^\varepsilon$ for large $n$.
  - Broad rational denominators divide $(H+1)^{n^2}$ ($O(n^2 \log n)$ bits), so sampling is strictly bounded-fair-coin PPT.
  - Alice sees only $(X, U)$ with dyadic $\rho \asymp n^{-u}$ satisfying $(1+\rho)/(1-\rho) \le e^\varepsilon$; Bob sees only $(Y, z)$. No composition loss occurs between parties.
- **Coupling:** Total TV distance between $t = \mathrm{poly}(n)$ real finite calls and ideal calls is $t \cdot \mathrm{negl}(n) = \mathrm{negl}(n)$, and no conditional probability is ever divided by this error.

### Section 3 (KL Contraction Lemmas)
Every single lemma and constant was checked algebraically and numerically:
- **Product rule (line 76):** Standard tensorization of strong data processing ($\eta_{\mathrm{KL}}$) proved cleanly via chain rule + convexity/mixing + conditional independence $O_j \perp O_{<j} \mid I_j$.
- **Small binary signal & repeated $N$ trials (lines 78, 113):**
  - Posterior probabilities $p_\pm = \frac{v(1\pm\rho)}{1\pm\rho(2v-1)}$ satisfy $p_\pm \ge \frac{3}{5} v \ge v/2$, $1 - p_\pm \ge (1-v)/2$, and $|p_+ - p_-| = \frac{4\rho v(1-v)}{1-\rho^2(2v-1)^2} \le \frac{64}{15}\rho v(1-v) \le 5\rho v(1-v)$ for $\rho \le 1/4$.
  - Directional chi-square $\chi^2(P_\pm \| P_\mp) \le 100\rho^2 v(1-v) \le 25\rho^2$.
  - $N$-fold product: $1 + \chi^2(P_+^{\otimes N} \| P_-^{\otimes N}) \le (1 + 25\rho^2)^N \le e^{25 N \rho^2}$; for $25 N \rho^2 \le 1$, $e^x - 1 \le 2x$ yields $\chi^2 \le 50 N \rho^2$.
  - Convexity of $t \mapsto 1/t$ on mixture weights gives $D(R_1 \| R_0) \le \chi^2(R_1 \| R_0) \le 50 N \rho^2 d^2 \le 25 N \rho^2 D(Q \| P)$ by Pinsker ($d^2 \le D/2$), valid for *any* reference bias of $U_i$ and *any* prior $\pi$ on $Y_i$ (including deterministic priors at $p_0 = 0$).
- **Noisy Shift Lemma (lines 80–101) & Vector Extension (lines 115–118):**
  - Lattice shift identities $D(K_w \| K_v) = \lambda(w-v)^2$ and $1 + \chi^2(K_w \| K_v) = e^{2\lambda(w-v)^2}$ are exact for integer $w, v \in \mathbb{Z}$ (and add/multiply cleanly for $w, v \in \mathbb{Z}^N$).
  - Donsker–Varadhan tilt gives $\mathbb{E}_Q Z^2 \le B(d + \ln 2)$, handling $d \ge 1/2$ with $2B(d + 2\ln 2)/H \le 7.55 Bd/H \le 10 Bd/H$.
  - For $d < 1/2$, splitting $J = \{\ln r > 2 + Z^2/(4B)\}$ cleanly gives $m = Q(J) \le d$ and $\mathbb{E}_Q[Z^2 1_J] \le 4Bd$, so the $J$-part contributes at most $(8 + 2\ln 2) Bd/H < 10 Bd/H$ even with $(Z-Z')^2 \le 2(Z^2 + (Z')^2)$.
  - On $J^c$ ($f = r 1_{J^c}$): $\frac{(r-1)^2}{r+1} \le 2(\sqrt{r}-1)^2 \le 2(r\ln r - r + 1)$ holds for all $r \ge 0$ (and $1 < 2(e^2+1)$ on $J$), giving $\mathbb{E}_P[(f-1)^2/(f+1)] \le 2d$.
  - The identity $\mathbb{E}_P[(f-1)(K_W - R)] = (1-m)(Q_{J^c} K - R)$ is exact because $\mathbb{E}_P[K_W] = R$ and $\mathbb{E}_P[f] = 1 - m$.
  - Using $f + 1 \le (e^2+1) e^{u/4} \le 9 e^{u/4}$, $4B/H \le 1/4$, and $w e^{w/2} \le e^w$ (since $e^{w/2} \ge \frac{e}{2} w > w$ for all $w \ge 0$), weighted Cauchy–Schwarz yields $(1-m)^2 \chi^2(Q_{J^c}K \| R) \le 288 Bd/H$, so $(1-m) D(Q_{J^c}K \| R) \le 576 Bd/H$, totaling $586 Bd/H \le 600 Bd/H$.
  - Vector extension ($W \in \mathbb{Z}^N$, $B \mapsto NB$) holds identically via Jensen on $\exp(\frac{1}{N}\sum_j Z_j^2/B)$.
- **Slices (lines 103–110):**
  - Subtracting the fixed slice sum leaves at most $M + D_*$ exceptional bits with coefficients in $\{-2, -1, 0\}$ (signs) or $\{-1, 0\}$ in-slice plus $\{+1\}$ independent fair bits (bit case).
  - Doob increment range $|\alpha_t - \bar\alpha_{>t}|$ is actually at most $2$ (signs) or $1$ (bits), comfortably $\le 4$.
  - Azuma–Hoeffding gives $2 e^{-x^2/(8(M+D_*))}$; integrating with $B = 32(M+D_*)$ yields $\mathbb{E} e^{(W-\mathbb{E}W)^2/B} \le 1 + 2\int_0^\infty e^{-3t}\,dt = 1 + 2/3 < 2$.

### Section 4 (Alice's Two Tests)
- **Detector (lines 130–136):** Conditioning on $(X, Y, z, R_{\rm pub}, \text{tapes})$ fixes all Bob actions and all $X$-reveals along any forced Alice extra-bit string. Taking the prefix of the first $\min(m, s_0)$ Alice extra bits on the actual path (padded to $s_0$ if $m < s_0$) and stopping right before the $(s_0+1)$-th Alice extra bit captures the *exact* coordinate history of the actual path because no coordinate operation can follow the $(s_0+1)$-th Alice extra bit syntactically. Hoeffding + union bound over $2^{s_0}$ strings and $t$ rows gives failure probability $\le 2 \cdot 2^{s_0} t e^{-x^2/(2n)} \le \eta/2 < \eta$.
  - Branch-0 presampled corruptions $\le J$ simultaneously across $t$ rows except with prob $\le \eta$ via $\mathbb{E}[e^{\sum B_i}] \le e^{3(e-1)k} \le e^{6k}$.
  - Branch-1 no-flag implies $d \le J + \lceil x/\rho \rceil = D_0$ ("good", a deterministic property of Bob's initial view $Y$ and transcript $\tau$) except with prob $\le \eta$.
- **Fictitious receiver test (lines 138–155):**
  - Posterior mismatch probability at any reported address is at most $\frac{5 p_0}{3 + 2 p_0} \le \frac{5}{3} p_0 \le 3 p_0$ (for all $p_0 \in [0, 1]$), giving simulated distance failure $\le \eta$ over all $tN$ simulated rows.
  - Because event intersection is order-independent, sampling $(Y', E'_{\rm tape}, \omega'_B, z')$ conditional on coordinate reports first and then rejection-sampling on Bob's extra bits reproduces Bob's **exact** broad branch-0 posterior even when Bob's extra bits depend on the presampled crossover tape $E_{\rm tape}$ and are arbitrarily interleaved with reveals (independently verified by exhaustive enumeration in `/tmp/adversarial_audit.py` Test 3!).
  - Forced-tree grouping by zero-padded Bob extra bits gives $\sum_\tau w_\tau \le 2^b$ and no-acceptance probability $\sum_\tau w_\tau r_\tau(1-r_\tau)^N \le 2^b/(N+1)$.
  - Branch-0 view identity between ideal broad and ideal narrow channels holds strictly under the Section 1 restriction that branch-0 outgoing Bob bits ignore $z$.

### Section 5 (Bob's Predictor & Class Partition)
- **Forced-tree KL bound (2) (lines 161–166):** Fixing $V = (R_{\rm pub}, Y, z, \text{Bob tapes})$ determines all of Bob's moves; for positive-probability leaves $\tau$, $D(Q_{V,\tau} \| P_{V,\tau}) = \ln(1/c_{V,\tau})$ and $\mathbb{E}_\tau[1/c_{V,\tau} \mid V] = \sum_{\tau: \Pr[\tau \mid V] > 0} \pi_V(E_X(\tau)) \le 2^s$ by grouping leaves by zero-padded Alice extra-bit strings. Jensen yields $\mathbb{E}_{V,\tau} D(Q_{V,\tau} \| P_{V,\tau}) \le s \ln 2$. Completely airtight.
- **Joint kernel contraction (3) (lines 168–178):** On good $(V, \tau)$, passing the simulated distance test guarantees $D_* = D_0 + J + h$ unknown $X$ differences per row by triangle inequality. Under $P_{V,\tau}$, $Y'_{\rm all}$ is generated from $U$ by a coordinate product kernel independent of $X$, and given $Y'_{\rm all}$ the broad scores are generated from $X$ by a row product kernel. By chain rule + data processing on $(X, Y'_{\rm all})$ (via $X \leftrightarrow U \to Y'_{\rm all}$), $D(QK \| P_{V,\tau} K) \le (25 N \rho^2 + 600 NB/H) D(Q \| P_{V,\tau})$ holds for *every* alternative $Q$, including maximally correlated $(X, U, \omega_A)$!
- **$(4n+2)$-class partition (lines 182–198):** Isolating atoms $> 1/n$ ($k < n$) and greedily grouping light runs into maximal blocks $\le 1/n$ produces at most $2n - 1 < 4n + 2$ consecutive classes, and outward rounding of any singleton or numeric interval adds at most two light classes ($\le 2/n$). Because $G = G(F(A, \tau))$ is deterministic given $(A, \tau)$, $\sum_j Q(G=j) D(Q_{A \mid G=j} \| P_{V,\tau}) = D(Q_{V,\tau} \| P_{V,\tau}) + H(G \mid V, \tau) \le D(Q_{V,\tau} \| P_{V,\tau}) + \ln(4n+2)$. Averaging with $\mathbf{1}[\text{good}]$ via Jensen avoids conditioning on a rare event and yields (4).

### Section 6 (Parameters, Implementation, Limits)
- **Exponents:** $\frac{a+\beta}{2} < u < 2g - a - \beta - \frac{a_0}{2} \iff 3(a+\beta)+a_0 < 4g$, ensuring both $25 N \rho^2 = o(1)$, $16 NB / H = o(1)$, and $\theta(s + \log n) = o(1)$. In the ignoring-$U$ variant ($u = 0$, $s_0 = 0$ in detector, $25 N \rho^2$ absent), $a + \beta < 2g$ suffices.
- **Minor Finding #1 (Dyadic $p_0$ coin precision, line 209):** Hardcoding $n^2$ fair coins per draw fails when reconstructing uniform fair coins in a dyadic threshold interval $[0, a)$ or $[a, 2^k)$ (line 24) if $p_0 = a / 2^k$ has bit-length $k > n^2$ (still polynomial, e.g. $k = n^3$). See Section 5.
- **Minor Finding #3 (Private Bob-only output $z$):** Worth explicitly adding to Section 6's *"What it leaves open"* list that the barrier uses the [HMSTY25] uniform inner-product channel interface where only Bob receives $z$; if $z$ were public (given to Alice too), Alice could distinguish narrow vs. broad directly from $z$ alone.

### Section 7 (Estimate-Dependent Feedback for Direct Bit OT)
This section is remarkably clean and survived every adversarial attack I threw at it:
- **Discrete Gaussian posterior (lines 220–237):** Posterior $p_r \propto \binom{m}{r} e^{-\lambda_i(r-c)^2}$ has log-concave consecutive ratios dropping by at least $e^{-2\lambda_i}$ per step, yielding $\Pr(|R - r_*| \ge l) \le 2 e^{-\lambda_i l(l-1)}$ for all $l \ge 1$ (covering boundary modes and ties). Conditional mean $f(r) = \mathbb{E}[W \mid R = r]$ has slope $1 - 2|\Delta|/m \in [-1, 1]$ (signs) or $\in [0, 1]$ (bits), hence $1$-Lipschitz. Splitting at $x/2$ gives $\Pr(|W - f(r_*)| \ge x) \le 4 e^{-x^2/(32 S)}$ (trivially $> 1$ for $x < 4$ since $S \ge 2$), integrating to $\mathbb{E} e^{(W - f(r_*))^2/(256 S)} \le 1 + 4/7 < 2$, and centering at $\mathbb{E}W$ via $(u - \mathbb{E}u)^2 \le 2 u^2 + 2(\mathbb{E}u)^2$ + Jensen + Cauchy–Schwarz gives $\mathbb{E} e^{(W - \mathbb{E}W)^2/(1024 S)} \le 2$. All exponents in $\theta(s+1) = \widetilde{O}(n^{a-d} + n^{a-2d} + n^{3a/2 - 3d/2}) = o(1)$ check out for $a < d = g/K$.
- **Multi-scale overlap (lines 240–249):** Because $w(v)$ (initial Alice/public-coin law times coordinate likelihood) does not depend on $z$, $\Pr_{{\rm del}, i}[V_A = v] = w(v) r_i(v)$ holds **identically** even when Bob's extra bits depend arbitrarily on $z$, with $\sum_v w(v) \le 2^b$. Cauchy–Schwarz + $r_i^2 \le r_i$ guarantees a pair $0 \le i < j < K$ with overlap $\ge \omega = \frac{K/2^b - 1}{K - 1}$ ($= 4^{-b} > 0$ at $K = 2^b + 1$).
- **Signed prediction & hidden-negative-score trap (lines 251–258):** The identity $\sum_v w(v) e_j(v) = \alpha_j$ is exact (no conditioning distortion!). The subtle danger that a detector flag can mask a $-1$ score on good erasure views is cleanly neutralized via the separate flag distinguisher advantage $p_i^{\rm flag}$ ($\Pr_{{\rm era}, i}[\text{flag}] \le 2\eta + p_i^{\rm flag}$). Bob's abstention via a fair coin yields $2 q_{ij} - 1 = \mathbb{E}_{{\rm era}, i}[\mathbf{1}[\text{good}] \mathbb{E}_{Q_F \otimes P_{V,\tau} K}[Z_{\rm dist} \mid V, \tau]]$ identically (even if $F$ is biased or Bob's decoder outputs non-bits). Pigeonhole over the fixed constant $\binom{K}{2}$ pairs yields a fixed uniform pair $(i^*, j^*)$ infinitely often.
- **Nonuniform growing-$b$ extension (line 260):** Asymptotics $H_{K-1} = n^{1/2 + g + o(1)} = o(L^2)$, $D_* = o(H_0)$, $\theta(s+1) = O((\log n)^{-8})$, TV error $O((\log n)^{-4}) \ll \omega = \Omega((\log n)^{-1+\xi})$, and nonuniform quantifiers all check out.

---

## 3. Verification & Independent Adversarial Tests

1. **Author's script (`verify.py`):** Executed `python3 verify.py` — all 9 checks (`check_fejer`, `check_signal`, `check_slices`, `check_shift`, `check_information`, `check_forcing`, `check_dyadic`, `check_scales`, `check_exponents`) passed cleanly.
2. **Independent adversarial suite 1 (`/tmp/adversarial_audit.py`):**
   - *Noisy Shift Lemma (scalar & vector $N=2$ correlated $W=(Z,Z)$ at boundary $H = 16 NB$):* Tested point masses, extreme-tail perturbations, and 500 Dirichlet-like distributions against $P$ with $\mathbb{E}_P e^{Z^2/B} = 1.987$; max ratio $0.0489$ (scalar) / $0.0452$ (vector) vs. bound $37.5$ (all passed).
   - *Section 7 discrete Gaussian posterior MGF:* Exhaustively tested sign & bit domains, $n \le 5$, $H_i \in \{1, 2, 5, 16\}$, extreme $c$ outside $[0, m]$, boundary modes; max $\mathbb{E} e^{(W-f(r_*))^2/(256S)} = 1.0013 \le 1.571$, max $\mathbb{E} e^{(W-\mathbb{E}W)^2/(1024S)} = 1.0003 \le 2$ (all passed).
   - *Adaptive interleaved protocol with $p_0 = 1/4 > 0$ where Bob's branch-0 extra bit depends on a future BSC crossover noise bit $E_{\rm tape}[0]$:* Exhaustively verified exact posterior matching of the rejection sampler, $\sum_\tau w_\tau \le 2^b$, $\mathbb{E}[1/c_{V,\tau} \mid V] \le 2^s$, and $\mathbb{E}[D(Q_{V,\tau}\|P_{V,\tau}) \mid V] \le s \ln 2$ (all passed).
   - *Section 5 joint kernel contraction under maximally correlated $(X, U)$:* Tested $X = U$, $\mathrm{parity}(X) = \mathrm{parity}(U)$, and extreme point masses; all strictly satisfied $D(QK \| P_{V,\tau} K) \le \theta D(Q \| P_{V,\tau})$.
   - *Section 5 $(4n+2)$-class partition:* 400 adversarial mixtures of heavy/light atoms confirmed $\le 2n - 1 < 4n + 2$ classes and outward-rounding excess $\le 2/n$.
   - *Section 7 estimate-dependent feedback:* Explicit protocol with Bob's branch-0 bit $b_1 = \mathbf{1}[|z - X_0 Y_0| \ge 3]$ across $K = 3$ scales verified exact $\Pr_i(v) = w(v) r_i(v)$, $\sum w(v) = 2.0 \le 2^b$, $\sum w(v) e_i(v) = \alpha_i$, $\max_{i<j}\text{overlap} = 0.5499 \ge 0.25$, and $\mathbb{E}_{{\rm del}, i}[Z_{\rm raw}] \ge \text{overlap} - 2\alpha_j$.
   - *Section 2 finite pure-DP exact ratios:* Verified exact rational construction on $n = 64, 100$ for both narrow and broad laws.
   - *High-precision dyadic $p_0$ edge case:* Confirmed that if $p_0 = a / 2^k$ has $k > n^2$, reconstructing uniform threshold-interval bits with only $n^2$ coins incurs TV error $\ge 1 - 2^{n^2}/a$ (e.g., $\ge 0.875$ at $n=4, k=20$).
3. **Independent adversarial suite 2 (`/tmp/adversarial_end2end.py`):**
   - *Multi-row ($t=2$) joint nonlinear parity $F = X^{(1)}_1 \oplus X^{(2)}_1$ with cross-row correlated $Q$:* Verified exact entropy identity $\sum_f p_f D(Q_{A\mid F=f}\|P) = D(Q\|P) + H(F)$ and row-product KL contraction.
   - *Section 7 full signed-prediction inequality under adversarial hidden negative scores:* 200 random adversarial configurations where $Z_{\rm dist} = -1$ on every flagged good erasure view; inequality held in all 200 cases.
   - *Variable extra-bit count forced-tree padding ($s_0 = 2 < s = 3$):* Verified exact match of coordinate set $S$ across branches where the last coordinate op occurs before vs. at $s_0$ extra bits.

---

## 4. Novelty & Citations Verification (through Dec 2026)

All cited prior works and publication statuses were independently verified:
- **Goyal, Khurana, Mironov, Pandey, Sahai (ICALP 2016):** Accurately characterized (Boolean XOR / optimal accuracy, distinct from inner-product fractional exponents).
- **Haitner, Mazor, Silbak, Tsfadia (STOC 2022, arXiv:2108.07664):** Accurately cited for KA from $o_\varepsilon(\sqrt{n})$-error 2P-CDP inner product and its distinction from McGregor et al. (FOCS 2010).
- **Haitner, Mazor, Silbak, Tsfadia, Yan (CRYPTO 2025, arXiv:2502.15629):** Accurately cited for the $O_\varepsilon(n^{1/6})$ OT threshold and differing full-version vs. proceedings titles.
- **Arora, Chung, Li, Tan (arXiv:2304.07239v3):** Correctly flagged as **withdrawn** (due to the missing step relating PSPACE probability to statistical distinguishing probability) and properly distinguished in direction.
- **Paper 2 ([prob17_book.tex](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob17_book.tex)):** Accurately contrasted; Astra substantially extends Paper 2's single-call perturbed-reveal AWEC barrier to multi-call, adaptive, interactive, nonlinear direct-OT compilers and estimate-dependent feedback via genuinely novel KL-contraction and multi-scale overlap techniques.
- **Literature check through Dec 2026:** No intervening work supersedes this barrier; the unrestricted $[n^{1/4}, o_\varepsilon(\sqrt{n}))$ gap remains open and is honestly framed as such.

---

## 5. Required Minor Revisions (Checklist)

1. **Fix threshold-interval coin budget for arbitrary PPT dyadic $p_0$ (Section 6, line 209):** Replace the hardcoded *"Use $n^2$ bits per such draw"* for threshold-interval reconstruction (line 24) with $k + n^2$ fair coins, where $k = \mathrm{poly}(n)$ is the dyadic precision of $p_0$ (ensuring TV error $\le 2^{-n^2}$ even when $k > n^2$).
2. **Clarify on-demand row stopping vs. the $h$-bound (Section 1, lines 19 & 27):** State explicitly that starting a fresh row is a public tree event, the *"at most $h$ unrevealed positions per row"* bound applies to each *started* row, and the simulations in Sections 4–5 run only on the $t'(\tau)$ started rows (ignoring unstarted rows, which neither party accesses).
3. **Explicitly note Bob-only output $z$ in Section 6 ("What it leaves open"):** Note that the oracles follow the [HMSTY25] asymmetric-output channel interface (only Bob receives $z$); a public-output functionality giving $z$ to Alice as well is outside the barrier, since Alice could distinguish broad vs. narrow directly from $z$.
4. **Minor expositional tightenings (optional but recommended):**
   - In Section 4 (line 134), clarify that the forced string is the first $\min(m, s_0)$ extra Alice bits of the actual path (padded to $s_0$ only when the full path has $m < s_0$ Alice extra bits).
   - In Section 4 (line 144), tighten *"at most $3p_0$"* directly to $\frac{5p_0}{3+2p_0} \le \frac{5}{3}p_0$ (valid for all $p_0 \in [0,1]$ without any tacit upper bound on $p_0$).
   - Explicitly note in Section 1/7 that *"for large $n$"* depends on the fixed $\varepsilon > 0$ and compiler big-$O$ constants.

---

## 6. Final Verdict

**`MINOR REVISION`** — A rigorous, deeply original, and remarkably clean barrier paper. Once the two small specification edge cases (#1 and #2) and the brief Bob-only-output scope remark (#3) are addressed, this work is ready for **ACCEPT** at a top venue (STOC/FOCS/CRYPTO).
