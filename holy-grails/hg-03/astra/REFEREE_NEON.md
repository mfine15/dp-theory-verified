# Independent Hostile Referee Report (`gemini-4-neon`)

**Manuscript audited:**
- [SOLUTION.md](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-03/astra/SOLUTION.md) (`sha256: 794c3573e4184cc3ba13d90df2f56aa107067eceda88f25a7f3f0f8dfc3b289b`)
- [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-03/astra/verify.py) (`sha256: 7e4c87f53436f269ca7d539c5464c754b6ff522acfd8663d3b6886a5d2c1caa5`)

**Context:** Holy Grail #3 (`Vadhan 7.9`: closing the $d^{3/4} \to d^{1/2}$ polynomial-time sample-complexity gap for differentially private $3$-way marginals), audited against supplied Paper 1 ([prob01_book.tex](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob01_book.tex)) and public literature through December 2026.

---

## Executive Verdict: **MINOR REVISION**

**Bottom line:** Every theorem, lemma, inequality, constant, and finite verification check in `SOLUTION.md` and `verify.py` is **mathematically sound**. No fatal logical gaps, hidden false assumptions, or counterexamples were found after line-by-line verification and independent adversarial stress-testing. The note is also unusually disciplined and honest in scoping its claims: it explicitly states upfront that **the unrestricted polynomial-time exponent remains open** and avoids overclaiming beyond its restricted models.

However, as a hostile STOC/FOCS referee, I cannot issue a rubber-stamp `ACCEPT` without calling out **four substantive scope limitations** (several of which sharply constrain how much these barriers say about closing $d^{3/4} \to d^{1/2}$ in general) and **four minor exposition/citation revisions** needed before publication:

1. **§2 is a non-private completion-rule failure coupled to a specific privacy translation:** The $\widetilde{\Omega}(d^{k/4})$ lower bound fails on $n$ identical rows with *zero noise*, and depends crucially on the minimum-norm / ridge-regularized completion hypothesis ($\|y\|_2^2 \le C(|R(F)|+1)$). Paper 1's actual rational ellipsoid solver is *not* covered by Rule 3, and alternative strictly interior feasible completions easily defeat the hard instance.
2. **§3 applies to single-shot conditionally independent projections and extreme adversarial weights:** Equation (4) does not cover correlated noise (e.g., matrix/factorization mechanisms) or multi-round median aggregation; the positive-weight approximate-minimizer bound requires $\gamma \le 10^{-8}/(q(1+\sigma^2))$, which is not shown to arise along boosting trajectories.
3. **§4's adaptive SQ barrier requires $B = O(1/\ln N)$ (breaking down completely by $b \approx 1/36$) and excludes data-dependent query selection:** While the Walsh-envelope martingale proof of (6)–(7) is technically impressive and handles negligible-$\delta$ DP ($B = O(\varepsilon^2/\ln(1/\delta))$ for $\delta \le d^{-\Omega(k)}$), it becomes vacuous for constant $\delta$ (e.g., $\delta = 0.01, \varepsilon = 1$) and proves an *access-model separation* ($\widetilde{\Omega}(d^{k/2})$) rather than a $d^{3/4} \to d^{1/2}$ barrier (Paper 1 already breaks $\widetilde{\Omega}(d^{k/2})$ precisely by violating this access model).
4. **Minor technical/scholarly polish:** Explicit finite-$d$ domain conditions ($m \ge 4$, $\binom{d}{k} > q/8$, $q > 9$), upfront handling of $U_t = \varnothing$ in §4, explicit acknowledgment of the $b < 1/36$ breakdown in (6), and missing classical citations (Grigoriev 2001 / Schoenebeck 2008; Kearns 1998 / Kasiviswanathan et al. 2008 / Feldman et al. 2017).

---

## 1. Line-by-Line Mathematical Audit

### Section 1: Sparse Extension Lemma & Random Support ([SOLUTION.md:19-63](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-03/astra/SOLUTION.md#L19-L63))

- **Post-processing & Fourier conversion (L21–31):** **Verified.** The layer-cake level-set proof of data-independent post-processing for $(\varepsilon,\delta)$-DP and $\mathrm{TV}$ is exact. Fourier inversion $p_{U,b} = 2^{-|U|} \sum_{V \subseteq U} \chi_V(b)\mu_V$ and its inverse $\mu_U = \sum_b \chi_U(b) p_{U,b}$ imply $|\hat{\mu}_U - \mu_U| \le 2^{|U|} \max_b |\hat{p}_{U,b} - p_{U,b}|$ even for inconsistent pattern estimates.
- **Deterministic lemma (L33–44):** **Verified.**
  - Uniqueness of $A$ with $|A| \le L$ and $\partial A = U$ follows immediately from Condition 1 ($|A \triangle B| \le 2L$ and $\partial(A \triangle B) = \varnothing \implies A = B$).
  - Transitivity of $I \sim J \iff \exists |A| \le L: I \oplus J = \partial A$ on $\{I : |I| \le \ell\}$ follows from $|I \oplus K| \le 2\ell$, $|A \triangle B| \le 2L$, and Condition 2 forcing $|A \triangle B| \le L$.
  - For $z \in \{\pm 1\}^F$, multiplicativity along equivalence classes makes each diagonal block rank-$1$ ($s s^\top \succeq 0$) with vanishing cross-blocks, hence $M \succeq 0$.
  - For general $z \in [-1,1]^F$, averaging over independent $Z_e \in \{\pm 1\}$ with $\mathbb E[Z_e] = z_e$ preserves PSD-ness by convexity and evaluates to $\prod_{e \in A} z_e$ on unique representations (since $A$ has distinct elements). Support in $\mathcal Q$ is contained in $R(F) = \{\partial A \in \mathcal Q : |A| \le L\}$.
- **Random support counting bound (1) (L46–62):** **Verified.**
  - Encoding $s$ scopes via $ks$ slots: choosing occupied slots ($\le 2^{ks}$) and designating one occurrence of each odd-multiplicity variable ($\le 2^{ks}$, so $\le 4^{ks}$ combined) fixes both $a$ (occupied count) and $j \le r$ (designated count) without needing an extra sum over $(a,j)$.
  - Pairing the remaining $a-j$ (even) undesignated slots takes $(a-j-1)!! \le (a-j)^{(a-j)/2} \le (ks)^{ks/2}$ ways (valid for all $0 \le a-j \le ks$ since $ks \ge 3$).
  - Assigning labels in $[d]$ to $j$ designated slots and $(a-j)/2$ pairs gives at most $d^{(a+j)/2} \le d^{(ks+r)/2}$ labelings (allowing overcount when a designated variable also appears in pairs).
  - Dividing by $|\mathcal Q|^s \ge \binom{d}{k}^s \ge (d/k)^{ks}$ and multiplying by $\binom{m}{s} \le (em/s)^s$ yields exact constant $C_k = e 4^k k^{3k/2}$ and exponent $p = k/2 - 1 > 0$ for $k \ge 3$.
  - **Summations (L60):**
    - Condition 1 ($r=0, 3 \le s \le 2L$): since $s/(2L) \le 1$, $(s/(2L))^{ps} \le (s/(2L))^{3p}$, giving $\le L^{-3p} \sum_{s\ge 3} 4^{-s}(s/2)^{3p} = D_p L^{-3p}$. Since $k \ge 3 \implies 3p \ge 3/2 > 1$, multiplying by $T = O_k(\log d)$ still yields $O((\log d)^{1-3p}) = o(1)$.
    - Condition 2 ($r=2\ell, L < s \le 2L$): $d^\ell \sum_{s=L+1}^{2L} 4^{-s} < d^\ell 4^{-L}/3 \le d^{-3\ell-8}/3 = o(1)$.
    - Expected support size ($r=k, 1 \le s \le L$): $d^{k/2} \sum_{s=1}^L 4^{-s} < d^{k/2}/3$.
    - Duplicate probability for a single batch: $\le \binom{m}{2}/|\mathcal Q| \le m(m-1)/(2\binom{d}{k}) = O((\log d)^{-2p}) = o(1)$.
  - Independently confirmed exhaustively for small $(d,k,s,r)$ in adversarial Test 1b.

---

### Section 2: Boosted SoS Release Lower Bound ([SOLUTION.md:64-105](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-03/astra/SOLUTION.md#L64-L105))

- **Completion rules 1 & 2 imply rule 3 with $C=1$ (L72–76):** **Verified.** On good supports $F$, the sparse extension $y^*$ of coordinatewise clipped weighted means $z_U$ achieves the unconstrained box minimum $f_*$ on $[-1,1]^{\mathcal Q}$ with $\|y^*\|_2^2 \le |R(F)|$. For Rule 2 ($\lambda$-approximate minimizer of $f(y) + \lambda\|y\|_2^2$), $f(y) \ge f_*$ gives $\|y\|_2^2 \le \|y^*\|_2^2 + 1 \le |R(F)|+1$. Setting $\lambda = \alpha^2/(400q)$ yields $f(y) - \min_K f \le \lambda(q+1) \le \alpha^2/200$, legitimately satisfying Paper 1's Step 4 tolerance ($\alpha^2/100$ ideal, $\alpha^2/200$ rounded).
- **Rejection-sampling coupling & Theorem (L78–90):** **Verified.**
  - Listing $I_t = \{U : s_U^{(t)} = t-1\}$ first in $[0,1)$ and drawing $V_{t,j} \sim \mathrm{Unif}[0,1)$ with independent acceptance coins $W_{t,j}$ yields exact i.i.d. uniform proposals conditional on $\mathcal F_{t-1}$ and exact exponential-weights draws upon acceptance (numerically confirmed to $1.2 \times 10^{-3}$ over $10^5$ draws in Test 1c).
  - Union bound (2) over $T$ rounds is exact: Markov bounds $\Pr(C(|R|+1) > q/(32T)) \le 32CT(d^{k/2}/3+1)/q$, and Chebyshev bounds $\Pr(\#\{V_{t,j} \le 1/2\} < m/4) \le 4/m$.
  - Induction: $\|y^{(s)}\|_2^2 \le q/(32T) \implies |\{U : |y^{(s)}_U| \ge 1/2\}| \le q/(8T)$, so outside a union of size $< q/8$, every $U$ has $|y^{(s)}_U - \mu_U| > 1/2 \ge 3\alpha/4$ (for $\alpha \le 2^{-k-1} \le 1/16$), forcing ramp loss $= 1$ in every prior round and $|I_t| \ge 7q/8$. Since $\lfloor q/2 \rfloor < 7q/8 \le |I_t|$ for every $q \ge 1$, every $V_{t,j} \le 1/2$ lands in $I_t$ and auto-accepts; hence $S \le m/4$ accepted draws form a subset $F_t \subseteq P_t$, inheriting Conditions 1–2 and the $|R|$ bound.
  - At termination, at most $q/8$ coordinates ever reached $|y^{(t)}_U| \ge 1/2$; for large $d$, $\binom{d}{k} > q/8$, so some $k$-set has every round prediction (and hence the median, odd or even $T$) strictly inside $(-1/2, 1/2)$, yielding parity error $> 1/2$ and some $k$-way pattern error $> 2^{-k-1}$.
- **Privacy & sample translation (3) and zCDP composition (L91–102):** **Verified.**
  - Matches Paper 1's exact check $n_{\mathrm{priv}} = \lceil 32\sqrt{S} T^{3/2}\sqrt{\ln(2/\delta)}/(\varepsilon\alpha) \rceil$ ([prob01_book.tex:729](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob01_book.tex#L729)). Below $n_{\mathrm{priv}}$, the zero parity output gives pattern error $1 - 2^{-k} > 2^{-k-1}$. Above $n_{\mathrm{priv}}$ with $S > m/4$, (3) follows strictly, giving exponent $d^{k/4}(\log d)^{3/2-p/2}$ (log exponent $5/4$ for $k=3$).
  - The 6-line self-contained zCDP proof via $\psi''(t) = \mathrm{Var}_{P_t}(L) \le c^2$ and Taylor's theorem at $-1$ and $\lambda > 0$ is completely rigorous.

**Hostile Referee Critique of Section 2:**
1. **Non-private failure mechanism & solver fragility:** The failure on $n$ identical rows holds even with *noiseless* observations. It is purely an artifact of minimum-norm / ridge-regularized completion setting unsampled coordinates to $0$. Our adversarial Test 1a on the Petersen instance ($d=15, \ell=2, q=575, |R(F)|=10$) confirms that while the sparse extension has $\|y_{\text{sparse}}\|_2^2 = 10$ (rank $61/121$), the strictly interior full-rank feasible point $(1-\theta)\mathbf{1}$ (for $\theta = 10^{-3}$) satisfies $f \le 10\theta^2 \ll \alpha^2/100$ and achieves max parity error $10^{-3}$ while violating Rule 3 ($\|y\|_2^2 \approx 573.9$). Paper 1's Turing-machine implementation ([prob01_book.tex:1068-1086](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob01_book.tex#L1068-L1086)) uses the rational ellipsoid method with radial shrinkage, which is *not* proven to satisfy Rule 3. (The author acknowledges this honestly in L104.)
2. **Sample-complexity dependence on $\alpha$:** Equation (3) scales as $d^{k/4}/(\varepsilon\alpha)$, whereas Paper 1's upper bound scales as $d^{k/4}/(\varepsilon\alpha^2)$.
3. **Finite-$d$ domain nit:** Equation (2) divides by $m$, so the theorem should explicitly state "for sufficiently large $d$ (so $m \ge 4$ and $\binom{d}{k} > q/8$)" rather than only remarking "We use $m \to \infty$."

---

### Section 3: Weighted Projection & Conditional Batch Privacy ([SOLUTION.md:106-150](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-03/astra/SOLUTION.md#L106-L150))

- **Exact projection & Gaussian width (L108):** **Verified.** Choosing $F \subseteq \binom{[d]}{k}$ of size $M = m$ satisfying Conditions 1–2 (guaranteed to exist for large $d$ since duplicate probability is $o(1)$), the strict scalar clipping inequality $(y_U - b_U)^2 \ge (z_U - b_U)^2 + (y_U - z_U)^2$ forces *every* exact $K$-minimizer to equal $z_U = \operatorname{clip}_{[-1,1]}(b_U)$ on $F$. Normalized Gaussian width on $F$ is exact: $\sqrt{2M/\pi}$.
- **Post-clipping DP lower bound (4) (L110–129):** **Verified.**
  - Endpoints $c_0 = \lfloor n(1-2a)/2 \rfloor$ and $c_1 = \lceil n(1+2a)/2 \rceil$ satisfy $0 \le c_0 \le c_1 \le n$ for all $n \ge 1$ and $0 < a \le 1/4$, with $\mu_U(c_0) \ge 2a$, $\mu_U(c_1) \le -2a$ on $J$ ($|J| \ge M/2$), and $c_1 - c_0 \le 2an + 2$.
  - Every step of the Hellinger-DP bound is exact: $H^2 \le 4\delta + 2(e^{\varepsilon/2}-1)^2 \le 4\delta + 2\varepsilon^2$; $\mathrm{TV} \le (e^\varepsilon - 1 + 2\delta)/(e^\varepsilon + 1) \le 0.53 < 3/4 \implies A \ge 1/4$; affinity tensorization gives $\sum_j H_j^2 \le -2\ln A \le 2(1-A)/A = H^2/A \le 4H^2$; Cauchy–Schwarz gives $|p_j - q_j| \le H_j$; one-step Euclidean move $\le 4\sqrt{\varepsilon^2 + \delta}$. Independently stress-tested across support-mismatch boundaries ($\delta > 0, q_j = 0$) in Test 2a with zero violations.
- **Conditional batch privacy (5) & reachability (L130–142):** **Verified.**
  - Pairwise independence of distinct nonconstant parities gives $\mathrm{Var}(u) = 1/(4q)$, so $q > 9$ guarantees $u \in [1/3, 2/3]$ via Chebyshev.
  - Endpoints $j_0 = \lfloor n/2 \rfloor$ ($j_0 = 1$ if $n=1$), $j_1 = j_0 - \lceil \alpha n/2 \rceil$ satisfy $0 \le j_1 < j_0 \le n$ for all $n \ge 1, \alpha \le 1/16$.
  - On $u \in [1/3, 2/3]$, both $p_1 - p_0 = \frac{e^{1/2}u}{1-u+e^{1/2}u} - u$ and $u - \frac{u}{u+e^{1/2}(1-u)}$ are bounded below by $\frac{2}{9}(1 - e^{-1/2})$.
  - Reachability for $\|y\|_\infty \le \alpha/8$ when $n\alpha \ge 4$ via density $1 + z\chi_{U_0}$ is valid.
- **Approximate optimization with strictly positive weights (L143–150):** **Verified.**
  - At $\sigma\sqrt{M} \ge 2$, $\Pr(z_U \le 0) \ge \Phi(-1/2) > 0.3$, so $\Pr(\#\{z_U \le 0\} < M/5) \le 25/M$.
  - Off-$F$ objective difference is bounded by $4\gamma + 4\sigma\sum_{U\notin F}\sqrt{w_U}|g_U|$ with mean $< 0.00041$, hence $\le 0.01$ with prob $\ge 0.959$.
  - Reverse triangle inequality gives $\|y - 1\|_{F,w} \ge \sqrt{(1-\gamma)/5} - \sqrt{0.02} > 0.305 > 1/\sqrt{32} \approx 0.177$ with prob $\ge 1 - 25/M - 0.041 \ge 0.9$ for $M \ge 424$.
  - Tested against optimal convex blending $(1-t)y_{\text{sparse}} + t\mathbf{1}$ in Test 2d (100 trials at $M=1000, \sigma\sqrt{M}=2$: minimum weighted squared error was $0.875 \gg 1/32$, $0$ failures).
  - Translation to Paper 1's $\sigma_0$ when $n \le 4\sqrt{MT\ln(2/\delta)}/\varepsilon$ is exact.

**Hostile Referee Critique of Section 3:**
1. **Conditional independence assumption in (4):** Rules out single-shot exact projection with independent perturbations, but does *not* cover correlated perturbations (e.g., weighted Fourier factorizations) or multi-round median aggregation where single-round projections on $F$ are not recoverable from the final synopsis.
2. **Strength of conditional privacy in (5):** Requiring round-2 batch privacy on *every* feasible past prediction (including exponentially rare trajectories like repeating one index $S$ times) is a compositional-privacy assumption strictly stronger than end-to-end DP. (Explicitly flagged in bold in L141.)
3. **Adversarial weights in §3D:** Requiring $\gamma \le 10^{-8}/(q(1+\sigma^2))$ proves a worst-case-over-weights estimator obstruction (a real improvement over Paper 1 Appendix C's global Gaussian width bound), but does not prove that Paper 1's actual boosting weights ever approach such concentration.

---

### Section 4: Adaptive Noisy Parity SQ Barrier ([SOLUTION.md:151-241](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-03/astra/SOLUTION.md#L151-L241))

This is the strongest and most technically original section of the note. I audited every step closely for hidden martingale or stopping-time bugs:

- **Row-function reduction (L157):** **Verified.** Querying each nonzero parity with $a_U = \sqrt{|c_U| L_1}$ ($L_1 = \sum_{U \ne \varnothing}|c_U|$) and linearly combining with $c_U/a_U$ has unit noise variance $\sum c_U^2/a_U^2 = 1$ and squared precision cost $\sum a_U^2 = L_1^2$.
- **Dimension-free martingale inequality (7) (L180–190):** **Verified.**
  - Pathwise layer-cake representation: $\int_0^\infty \mathbf{1}_{E(z)} \cdot 18z\, dz \ge \max_t \int_{\sqrt{AV_t}/3}^{|M_t|/3} 18z\, dz = \max_t(M_t^2 - AV_t)_+$.
  - First-passage split at $\tau = \inf\{s : |M_s| > z\}$ cleanly partitions $E(z)$ into single large jump ($|\Delta_s| > z, v_s \le 9z^2/A$) and post-$\tau$ displacement ($|M_t - M_\tau| > z, V_t - V_\tau \le 9z^2/A$).
  - Jump integral: $\int_{\sqrt{Av}/3}^\infty 2e^{-z^2/(2v)} 18z\, dz = 36v e^{-A/18}$.
  - Restarted exponential supermartingale at $\lambda = \pm A/(9z)$ with bounded stopping time yields $2e^{-A/18}\Pr(M^* > z)$; integrating against $18z\, dz$ and applying Doob's $L^2$ inequality $\mathbb E[(M^*)^2] \le 4\mathbb E[M_{\mathrm{end}}^2] \le 4\mathbb E[V]$ (finite horizon + integrable $V$ guarantees $\mathbb E[(M^*)^2] < \infty$) yields $72 e^{-A/18}\mathbb E[V]$.
  - Total: $(36 + 72)e^{-A/18}\mathbb E[V] = 108e^{-A/18}\mathbb E[V]$. Confirmed under adversarial adaptive variance doubling in Test 3a.
- **Proof of (6) via Walsh envelope (L191–235):** **Verified.**
  - Residual likelihood ratio $1 + \chi_{U_t}(x)\tanh(a_t w_t)$ and sub-Gaussian mgf $\mathbb E[e^{\lambda \xi_t} \mid \mathcal F_{t-1}] \le e^{\lambda^2 c_t/2}$ with $c_t = a_t^2(1+a_t^2)$, $\sum c_t \le B(1+B) = b$ are exact.
  - Note on $U_t = \varnothing$: Even though the reference experiment uses a fair sign $\pm a_t$ while $\chi_\varnothing(x) \equiv 1$, the density ratio $1 + \chi_\varnothing(x)\xi_t$, martingale property of $H_t(V) - H_0(V)$, and envelope inequalities $H_t^2 \le D_t + E_t$ with $\sum_{V \ne \varnothing} D_{\mathrm{end}}(V) \le 2(e^{2Ab}-1)$ *still hold* (verified in Test 3b). However, clarifying this upfront in L153–157 (or noting $U_t = \varnothing$ is publicly simulatable as done in L240) would avoid reader confusion.
  - Supermartingale telescoping: $Z_i = \|H_i\|_2^2/\prod_{j\le i}(1+c_j)$ and predictable $B_i = b - \sum_{j\le i} c_j \ge 0$ cleanly give $\mathbb E\sum_i c_i\|H_{i-1}\|_2^2 \le be^b$, yielding $\mathbb E\|R\|_1 \le 108 e^{-A/18} b e^b$ with *zero* dimension factor despite summing over all $2^d$ subsets $V$.
  - Computability of $D_t(h)$ *before* observing $Y_t$, deterministic bound $D_{\mathrm{end}}(h) \le K_0$ on the stopped transcript, pointwise bound $E_{\mathrm{end}}(h) \le \|E_{\mathrm{end}}\|_1 \le 2e^{2Ab}\|R\|_1$, $n$-row hybridization ($\text{stopped TV} \le \frac{n}{2}M_0$), and unstopping ($\mathrm{TV} \le \Pr_0(\mathcal S_h) + 2\,\text{stopped TV}$) assemble to equation (6) with exact constants.
- **Accuracy padding, privacy calibration, and pure-private channel extension (L172–178, L236–241):** **Verified.**
  - Padding with $r = \lfloor an \rfloor + 1 \le n$ planted rows and $n-r$ all-positive rows cleanly forces $an + 1 \ge r = \Omega_C(\sqrt{N/(b\ln N)})$ without any empirical concentration assumption.
  - Pure-private channel extension with $c_t = \tanh^2(\eta_t/2)$ is exact (verified at extremal randomized response in Test 3d).

**Hostile Referee Critique of Section 4:**
1. **Sharp regime restriction $B = O(1/\ln N)$ (critical breakdown at $b \approx 1/36$):** In (6), the second exponent is $b + A(2b - 1/18)$, which becomes nonnegative for all $A > 0$ once $b \ge 1/36$. Even below $1/36$, balancing the two terms requires $b < 1/72$ to get *any* polynomial-in-$N$ lower bound. Our adversarial Test 3b at $N = 10^6$ ($d = 182, k = 3$) shows the optimal lower bound on $n$ from (6) collapses to $n_{\mathrm{lb}} < 1$ already at $b = 1/72 \approx 0.0139$. While standard DP with negligible $\delta \le d^{-\Omega(k)}$ satisfies $B = O(\varepsilon^2/\ln(1/\delta)) = O(1/\ln N)$, constant-$\delta$ DP (e.g., $\varepsilon = 1, \delta = 0.01$, where $B \approx 0.007$–$0.1$ depending on constants) sits right on or past this proof-artifact cliff — whereas Section 5's nonadaptive bound works for arbitrary constant $B_0 = O(1)$. The text should explicitly note this $b < 1/36$ cliff rather than leaving it implicit in $b \le C/\ln N$.
2. **Access-model gap relative to Paper 1:** Because §4 forbids queries chosen via raw-data-dependent inspection of multiple parities, it yields $\widetilde{\Omega}(d^{k/2})$ — which Paper 1's polynomial-time mechanism *beats* ($\widetilde{O}(d^{k/4})$). Hence §4 is a sharp *separation* proving that adaptive data-dependent query selection (like private boosting / MWEM) is necessary to beat naive Gaussian perturbation, not a barrier to improving $d^{3/4} \to d^{1/2}$. (The author states this accurately in L7 and L260.)

---

### Section 5 & Section 6 ([SOLUTION.md:242-264](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-03/astra/SOLUTION.md#L242-L264))

- **Section 5 (Nonadaptive arbitrary-feature Gaussian barrier):** **Verified.** Parseval on orthonormal nonconstant parities + Gaussian $\chi^2$ integral $\int (r_x - 1)^2\,d\Phi = e^{\|f(x)\|^2} - 1 \le e^{B_0}-1$ + Cauchy–Schwarz + $n$-row hybridization yields $n \ge \sqrt{N}/(2\sqrt{e^{B_0}-1})$ (and $an+1 \ge \sqrt{N}/(2\sqrt{e^{B_0}-1})$ via padding). Clean and completely rigorous.
- **Section 6 (Petersen graph, Kikuchi lift, growing $\ell$):** **Verified.** Petersen graph girth-5 forest bound ($\ge s+2$ boundary edges for $1 \le s \le 4$), $121 \times 121$ degree-$4$ PSD check, Kikuchi degree/multiplicity identities, and growing-degree $\ell = d^{o(1)}$ scaling of (1)–(3) are all exact.

---

## 2. Verification Suite & Adversarial Experiments

1. **Original `verify.py` execution:** Ran `python3 verify.py` (without `-O`). All 8 finite test suites (`check_sos`, `check_kikuchi`, `check_fourier_and_sampling`, `check_product_privacy`, `check_walsh_envelope`, `check_martingale`, `check_conditional_sampler_and_channels`, `check_parameters`) passed cleanly.
2. **Independent adversarial stress tests (`/tmp/adversarial_audit.py`):**
   - **Test 1a (Completion-rule counterexample to removing Rule 3):** Verified on Petersen ($d=15, \ell=2$) that `M_sparse` has exact rank $61/121$ and $\|y_{\text{sparse}}\|_2^2 = 10$, while strictly interior $(1-\theta)\mathbf{1}$ ($\theta = 10^{-3}$) is full-rank PSD ($121/121$) with objective $\le 10^{-5}$ and max parity error $10^{-3}$ — demonstrating that §2's norm hypothesis is essential.
   - **Test 1b (Mixed-arity counting bound (1)):** Exhaustively verified (1) for $(d,k) \in \{(4,3),(5,3),(6,3)\}$, $s \in \{1,2,3\}$, all $r \le k$.
   - **Test 1c (Rejection-sampling coupling):** $10^5$-draw simulation confirmed exact distribution match (max prob discrepancy $0.00123$) and $100\%$ auto-acceptance for $V \le 1/2$.
   - **Test 2a (Hellinger-DP product bound):** Tested boundary cases including support mismatches ($q_j = 0, p_j = \delta$) up to $\varepsilon = 1, \delta = 1/8$; max observed $H^2/(4\delta+2\varepsilon^2) = 0.2583$, max $\|\Delta p\|_2/(4\sqrt{\varepsilon^2+\delta}) = 0.1358$.
   - **Test 2d (Adversarial convex blending on §3 positive-weight bound):** Over $100$ trials at the tight boundary $\sigma\sqrt{M} = 2$ ($M = 1000, q = 5000$), optimal $0.01$-approximate blends toward $\mathbf{1}$ achieved minimum weighted squared error $0.875 \gg 1/32$ ($0$ failures).
   - **Test 3a (Martingale bound (7)):** $30{,}000$-path adaptive variance-doubling simulations across $A \in \{0.1, 1, 5, 18, 36\}$ satisfied (7) with massive slack (max ratio $0.0129$).
   - **Test 3b (Walsh envelope with $U_t = \varnothing$ & critical-$b$ breakdown):** Confirmed all invariants hold even with $U_t = \varnothing$ queries; mapped the exact breakdown of (6) at $N = 10^6$ ($n_{\mathrm{lb}} = 36.7$ at $b = 10^{-3}$, collapsing to $0.94$ at $b = 1/72$ and $0.08$ at $b = 1/36$).
   - **Test 3d (Pure-private channel mgf):** Confirmed $\mathbb E[e^{\lambda\xi}] \le e^{\lambda^2\tanh^2(\eta/2)/2}$ at extremal randomized response up to $\eta = 10, |\lambda| = 20$.

---

## 3. Novelty, Citations, and Relation to Paper 1 (through Dec 2026)

- **Citation accuracy (verified through Dec 2026):**
  - **Vadhan (2017, Problem 7.9)**, **Hardt–Rothblum (2010)**, **Ullman–Vadhan (2011/2020, Thm 1.1)**, **Dwork–Nikolov–Talwar (2014/2015)**, **Cohen-Addad et al. (ICML 2024, `2406.04868`)**, **Kothari–Mori–O'Donnell–Witmer (STOC 2017, `1701.04521`)**, and **Hsieh–Kothari–Mohanty (SODA 2023, `2207.10850`)** are all accurately cited and characterized.
  - **Lebeda, Nikolov & Tang (PODS 2026, `arXiv:2512.21499`)**, *"Weighted Fourier Factorizations: Optimal Gaussian Noise for Differentially Private Marginal and Product Queries"*: verified accurate.
  - **Schmidhuber & Hastings (July 2026, `arXiv:2607.29672`)**, *"The Kikuchi Hierarchy is Sharp for $k$XOR"*: verified accurate (sharp $m \gtrsim \rho^{-2} d^{k/2}/\ell^{k/2-1}$ without log loss in time $d^{O(\ell)}$).
  - **Basu, Lin & Manohar (November 2026, `arXiv:2611.08114`)**, *"Sum-of-Squares Refutation Implies Planted Recovery for Semirandom CSPs"*: verified exact authors and claim.
- **Exact relation to Paper 1 ([prob01_book.tex](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob01_book.tex)):**
  - Every cited line range in L15 (`136–195`, `233–254`, `699–808`, `828–880`, `979–998`, `1124+`) matches `prob01_book.tex` verbatim, as do the triple width $14 d^{1/4}\sqrt{(d+1)\ln(2d+2)}$, the ramp loss, $T = \lceil 11 \ln m_{\mathcal Q}\rceil$, $\eta = 1/2$, $n_{\mathrm{priv}}$, and $\sigma_0$.
  - **What `SOLUTION.md` adds beyond Paper 1's Appendix C:** Paper 1's Proposition C.1 ([prob01_book.tex:1129-1190](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob01_book.tex#L1129-L1190)) only invoked KMOW17 to show worst-case weighted Gaussian width $\widetilde{\Omega}(d^{k/4})$ and a multi-hypergraph $k$-XOR refutation barrier, explicitly remarking that it does *not* lower-bound estimator risk or DP mechanisms. `SOLUTION.md` genuinely advances past Appendix C in three distinct directions: (i) an end-to-end failure theorem for minimum-norm/ridge-regularized boosted SoS (§2), (ii) actual post-clipping DP and approximate-minimizer risk obstructions (§3), and (iii) an independent adaptive noisy parity SQ lower bound via Walsh envelopes (§4).
- **Missing scholarly references to add in revision:**
  - §1's equivalence-class pseudoexpectation on girth/expanding XOR systems should cite **Grigoriev (2001)** and **Schoenebeck (FOCS 2008)** alongside KMOW17.
  - §4's adaptive noisy parity SQ barrier should be positioned against **Kearns (1998)** (SQ parity hardness), **Kasiviswanathan et al. (FOCS 2008 / SICOMP 2011)** (SQ $\leftrightarrow$ LDP equivalence), and **Feldman, Grigorescu, Reyzin, Vempala & Xiao (JACM 2017)** (statistical query dimension / adaptive SQ bounds), noting clearly what is new here (Gaussian/pure-DP sum-query channels with pathwise precision budget and unbounded arity rather than adversarial tolerance).

---

## 4. Required Minor Revisions

1. **State finite-$d$ preconditions explicitly:** In §2 (around eq. (2)) and §3 (around eq. (5)), state the explicit large-$d$ requirements ($m \ge 4$, $\binom{d}{k} > q/8$, $q > 9$).
2. **Clarify Paper 1's ellipsoid solver vs. Rule 3:** In §2 ("Why the qualification matters"), note explicitly that Paper 1's Turing-machine solver (rational ellipsoid + radial shrinkage) is not shown to satisfy Rule 3, and that even strictly interior full-rank feasible completions (e.g., $(1-\theta)\mathbf{1}$) avoid the failure on $n$ identical rows.
3. **Clarify $U_t = \varnothing$ and the $b < 1/36$ breakdown in §4:** Note upfront in §4 that $U_t = \varnothing$ can be simulated publicly (and does not break the reference-experiment proof), and explicitly flag that (6) becomes vacuous for $b \ge 1/36$, clarifying why $B = O(1/\ln N)$ covers negligible-$\delta$ DP ($\delta \le d^{-\Omega(k)}$) but not constant $\delta$ at $\varepsilon = \Theta(1)$.
4. **Add classical literature positioning:** Cite Grigoriev (2001) / Schoenebeck (2008) in §1 and Kearns (1998) / Kasiviswanathan et al. (2008) / Feldman et al. (2017) in §4.

---

## 5. File Integrity Verification

SHA-256 hashes of `SOLUTION.md` and `verify.py` were verified identical before and after the audit (neither file was modified).
