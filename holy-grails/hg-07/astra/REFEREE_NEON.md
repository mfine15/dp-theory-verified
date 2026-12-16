# Independent Hostile Referee Report (`gemini-4-neon`) — Holy Grail #7 (Astra)

**Target files audited (read-only):**
- [`SOLUTION.md`](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-07/astra/SOLUTION.md) (`sha256: aefd04c8d416783c05357efbb7617ffa4b6a88803a29ab343a57c2b5b586a0a5`)
- [`verify.py`](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-07/astra/verify.py) (`sha256: f90661411559095f6ecc561b92487080fcca3f82c532f0af730952dc0e30ca51`)

---

## Overall Verdict: **`BREAKTHROUGH CONFIRMED (ACCEPT)`**

I attempted to break every theorem, lemma, edge case, constant, and asymptotic quantifier in `SOLUTION.md`, both analytically and via independent adversarial Python scripts. **Every single main theorem and auxiliary proof holds rigorously.** Not only did the proofs survive hostile scrutiny, but the two core technical innovations—(i) the sharp saturation phase transition at $\mathrm{CD}^* = 2$ vs.\ $\mathrm{CD}^* = 3$ (combining exact Fourier cancellation, $(3,4)$-core peeling, and a girth-8 polynomial perturbation on moment-curve lines in $\mathbb{F}_q^3$), and (ii) the iterative Gaussian refinement proof of $\ln n_X = O(M/\gamma^2)$ shaving a full $\log M$ factor off Paper 5's proper floor—are genuinely novel, clean, STOC/FOCS/COLT-grade arguments. Only minor expositional nits (listed in §5) remain; none affect correctness.

---

## 1. Audit of Result #1 — Unweighted Global Hall-Ratio Characterization (Theorem 1)

**Claim:** Let $D$ be the supremum of $r \ge 1$ admitting a nonempty finite family $\mathcal{F}$ of realizable partial labelings on **distinct** $r$-element subsets of $X$ whose contradiction graph $G(\mathcal{F})$ satisfies $\alpha(G(\mathcal{F})) \le 2^{-r/8}|\mathcal{F}|$ (optionally with $|\mathcal{F}| \le \lceil 4n 2^{r/4} \rceil$ where $n = |\bigcup_{S \in \mathcal{F}} \mathrm{supp}(S)|$), and $H = \max(D, \mathbf{1}_{|C|>1})$. Then
$$H \asymp \log_2 K_{1/4,1/4} \asymp R^\to_{1/3}(\mathrm{EVAL}_C) \asymp \varepsilon n_{\mathrm{imp}}.$$

### Hostile Checks & Findings
1. **Is it genuinely unweighted, or does it secretly hide a weighted LP or fail on skewed classes?**
   - **Confirmed genuinely unweighted.** In the definition of $D$, every vertex of $G(\mathcal{F})$ has weight $1$, supports are pairwise distinct $r$-sets (no repeated vertices or repeated supports), and no distributions, protocols, or auxiliary hypotheses appear.
   - **How skewed/imbalanced witnesses are handled ("Removing weights", lines 57–61):** Given a finite restriction on $n \ge 16m$ coordinates ($m \ge 4$) with $W_m > 2^{m/2}$, i.i.d.\ sampling of $J = \lceil 4n 2^{m/2} \rceil$ tests from the optimal (possibly highly skewed) dual distribution $\nu$ converts arbitrary continuous weights into integer multiplicities. Each sampled test $S_j$ is then padded along its realizing row $c_j \in C$ to a **fresh** support $T_j \subseteq [n]$ of size $r = 2m$, additionally forcing $j \in T_j$ for $1 \le j \le n$ so the support union has exact cardinality $n$.
   - **Every numerical inequality checks out with room to spare:**
     - Chernoff/MGF bound: $\mathbb{E}[2^Y] = (1 + p_h)^J \le \exp(J 2^{-m/2})$ and $\Pr[Y \ge 2J 2^{-m/2}] \le \exp(-(2\ln 2 - 1) J 2^{-m/2}) \le \exp(-4(2\ln 2 - 1)n) \approx e^{-1.545 n} < 2^{-n}$, so a union bound over all $2^n$ labelings $h \in \{0,1\}^n$ succeeds with positive probability (yielding strict inequality $\alpha(G) < 2J 2^{-m/2}$).
     - Fresh support existence: for $1 \le j \le n$, $\binom{n - m - 1}{m - 1} \ge \big(\frac{n-m-1}{m-1}\big)^{m-1} > 15^{m-1} > 16m$ at $n = 16m$ ($m \ge 4$) and the ratio to $n$ increases with $n$. For $n < j \le J$, $\binom{n-m}{m} \ge ((n-m)/m)^m \ge 15^m > 64m 2^{m/2} + 1 \ge J$ at $n = 16m$ ($m=4$: $50{,}625 > 1{,}025$) and the ratio to $n$ increases with $n$.
     - Threshold alignment: at $r = 2m$, the family size cap $\lceil 4n 2^{r/4} \rceil = \lceil 4n 2^{m/2} \rceil = J$ matches identically, and $2J 2^{-m/2} = 2^{1 - m/2} J \le 2^{-m/4} J = 2^{-r/8} J$ holds for all $m \ge 4$ (tight at $m = 4$).
     - Monotonicity under padding: extending $S_j$ to $T_j \supseteq \mathrm{supp}(S_j)$ only shrinks the set of consistent labelings $h$, so $\alpha(G(\mathcal{F})) \le \max_h |\{j : h \text{ extends } S_j\}| < 2^{-r/8} J$.
2. **Small-domain & edge-case checks:**
   - $|X| < 16m$ (line 63): when $D < \infty$ and $m = \max(4, D+1)$, $|X| < 16m$ immediately implies $|C| \le 2^{|X|} < 2^{16m}$, so listing all rows gives $\log_2 K < 16m = O(H)$ without needing $16m$ coordinates for padding.
   - $|C| = 1$: $D = 0$, $H = 0$, $\log K = R^\to = \varepsilon n_{\mathrm{imp}} = 0$.
   - $|C| = 2$ (e.g., opposite bits on $1$ point): $D = 0$ (only one $1$-subset), so the one-bit convention $H = \max(D, \mathbf{1}_{|C|>1}) = 1$ is genuinely necessary and correctly included.
   - Duplicate/dummy columns: harmless in both directions (padding works on any genuine coordinates of $X$, and the reverse bound holds regardless of column duplication).
3. **Learner & reverse direction (lines 63–76):**
   - From $W_m \le 2^{m/2}$ ($m \ge 4$): $\Pr_h[\mathrm{err}(h) \le 1/3] \ge 2^{-m/2} - (2/3)^m \ge \frac{17}{81} 2^{-m/2} = \Omega(2^{-m/2})$ (checked at $m = 4$: $0.25 - 16/81 \approx 0.0525 > 0$).
   - List-to-protocol duality + compactness (lines 44–46, 68): checked carefully. For infinite matrices, deterministic protocols live in the compact finite-alphabet product space $[K]^C \times \{0,1\}^{[K] \times X}$, and each pair $(c,x)$ imposes a closed finite-coordinate inequality depending only on $E(c)$ and $\{D(j,x)\}_{j \in [K]}$, so Tychonoff/ultrafilter compactness + Carathéodory on cylinder algebras holds rigorously even for uncountable $C, X$.
   - Reverse repair bound (lines 70–74): $q \le 1/256$ protocol $\implies$ random message + i.i.d.\ $1/128$ bit-flip repair gives $W_r \le 2^{b + 1 + r h_2(1/128)}$, and $h_2(1/128) \approx 0.0659 < 1/8$ (certified by exact integers $128^{128} < 2^{16} 127^{127}$), giving $D \le \frac{b+1}{1/8 - h_2(1/128)} = O(b+1)$.
   - Privacy details (line 76): replacement-adjacency sensitivity $1$ gives weight/normalizer ratios $\le e^{\varepsilon/2}$, hence pure $\varepsilon$-DP; three failure events ($1/16 + 1/16 + 1/16 < 1/4$) and risk budget ($1/16 + 1/32 + 1/16 + 1/32 = 3/16 < 1/4$) are airtight.
4. **Adversarial Python test:** Built a 64-coordinate class with all columns effective and a 3:1 skewed witnessing distribution supported solely on 4 coordinates ($W_4 \ge 32/3 > 4$); explicit sampling + fresh-support padding produced $J = 1024$ distinct 8-supports with support union size exactly 64 and Hall ratio $\ge 8.83 \gg 2^{8/8} = 2$.

---

## 2. Audit of Result #2 — Sharp Saturation Cutoff at $\mathrm{CD}^* \le 2$ vs.\ $\mathrm{CD}^* = 3$ (Section 2)

**Claim:**
1. Every class (finite or infinite) with $\mathrm{CD}^* \le 2$ obeys $W_m \le 2(14m)^3$ for all $m \ge 1$ and has $O(1)$ one-way communication complexity and $\mathrm{PRDim}$.
2. For every prime $q \ge 3$, the moment-curve line system $C_q$ in $\mathbb{F}_q^3$ has $\mathrm{CD}^*(C_q) = 3$, $\mathrm{PRDim}(C_q) = \Theta(\log q)$, $R^\to_{1/3}(C_q) = \Theta(\log q)$, and $W_m(C_q) \ge \frac{2^m}{1 + (2^m - 1 - m)/q} \to 2^m$ as $q \to \infty$ for every fixed $m$.

### Hostile Checks & Findings
1. **§2.1 (Linear incidence system saturation $W_3 = 8$, lines 80–89):**
   - Verified every single Fourier coefficient by hand from scratch:
     - $w_{xy} = \frac{6}{B(s_\ell - 1)}$ for collinear $\{x,y\}$ on a line $\ell$ of size $s_\ell \ge 3$; $\sum_{y \in \ell \setminus \{x\}} w_{xy} = \frac{6}{B}$ is independent of $s_\ell$, so $s_x = \frac{6 d_x}{B}$ and $\sum_x s_x = 6$.
     - Conditional on Type 2 (prob $3/4$), $\Pr[\text{center} = x, \text{an end} = y] = \frac{d_x}{B} \cdot \frac{2}{d_x} \cdot \frac{1}{s_\ell - 1} = \frac{2}{B(s_\ell - 1)} = \frac{w_{xy}}{3}$ (symmetric in $x,y$!).
     - Degree 1: $\frac{s_v}{6}(+1) + \frac{s_v}{3}(-1/2) = 0$.
     - Degree 2: Type 1 contributes $+\frac{1}{4} w_{ab}$; Type 2 contributes $\frac{3}{4} \cdot 2 \cdot \frac{w_{ab}}{3} \cdot (-\frac{1}{2}) = -\frac{1}{4} w_{ab}$ (end-end product has mean $0$). Total $= 0$.
     - Degree 3: Type 1 mean $0$; Type 2 mean $\frac{1}{2}(+1) + \frac{1}{4}(-1) + \frac{1}{4}(-1) = 0$.
   - Automatic all-negative condition at min point degree $4$: verified rigorously (lines of size $\ge 3$ and point degree $\ge 4$ force $\ge 9$ points, hence an outside point $p \notin T$; at most $3$ lines through $p$ meet $T$, leaving $\ge 1$ disjoint line).
   - **Necessity check via adversarial counterexample:** Tested the Fano plane $PG(2,2)$ (7 points, 7 lines, line size $3$, point degree $3$, no disjoint lines): exact LP gives $W_3(\text{Fano}) = 7 < 8$, confirming that the all-negative hypothesis is strictly required at degree 3! Adding the all-zero row (`Fano + 0`) immediately restores $W_3 = 8$ with all 63 nonconstant Fourier coefficients vanishing. Also verified exact §2.1 cancellation on the sharp $(3,4)$-biregular affine plane $AG(2,3)$ (9 points, 12 lines, 129 vanishing coefficients).
2. **§2.2 ($\mathrm{CD}^* \le 2 \implies W_m \le 2(14m)^3$ & $O(1)$ communication, lines 90–98):**
   - Verified every step:
     - $W_3 < 8 \implies$ no complete depth-3 mistake tree $\implies$ each column has a branch $A_x$ with Littlestone dimension $\le 1$.
     - In a branch with no depth-2 tree, any column splits off $\le 1$ row on one side, so $|A_x \cap A_y| \ge 2 \implies |A_x \setminus A_y| \le 1$ and $|A_y \setminus A_x| \le 1 \implies |A_x \triangle A_y| \le 2$.
     - Maximal $C_4$-free retained set $R$ represents every omitted column up to $\le 2$ exceptional rows.
     - **Row/column asymmetry matches §2.1:** any nonempty induced subgraph of $(C_0, R)$ with all row degrees $\ge 3$ and all column degrees $\ge 4$ has distinct rows (by $C_4$-freeness), hence satisfies §2.1's degree-4 hypothesis, forcing $W_3 = 8$ (contradiction).
     - Peeling orients edges with row outdegree $\le 2$, column outdegree $\le 3$.
     - Hashing into $[14m]$: Bob performs at most $2 + 3 + 2 = 7$ comparisons per query (2 outgoing columns of row, 3 outgoing rows of representative, 2 exceptional rows), each false match has prob $\le 1/(14m)$, total query error $\le 1/(2m)$, union bound over $\le m$ points of a test gives $\ge 1/2$ conditional success, and guessing the 3 symbols succeeds with prob $\ge 1/(2(14m)^3)$, proving $W_m \le 2(14m)^3$.
     - Infinite classes: every finite test distribution lives on a finite restriction (one realizing row per test), so $W_m \le 2(14m)^3$ holds verbatim for infinite classes too! At $m = 62$, $2(14 \cdot 62)^3 \approx 1.31 \times 10^9 < 2^{31} = 2^{m/2}$, giving $O(1)$ communication/PRDim via §1 (and directly, hash range $[21]$ gives a $15$-bit $R^\to_{1/3}$ protocol on every finite restriction, extending to infinite classes by §1 compactness).
   - **Adversarial Python test:** Tested 150 random classes on $n \in \{4, 5\}$; all 51 classes with $W_3 < 8$ satisfied every single structural invariant of §2.2 with 0 failures.
3. **§2.3 (No $C_4$, no $C_6 \implies \mathrm{CD}^* \le 3$ for finite incidence graphs, lines 100–116):**
   - Verified every case of line contribution $C(\ell) = 2^{p_\ell} 0^{z_\ell} - 1 - (p_\ell - z_\ell)$ on a width-$m$ realizable cylinder $(S, y)$ with $k$ positives ($P = S \cap \ell_0$) and $m - k$ negatives ($N = S \setminus \ell_0$):
     - $\ell = \ell_0$: $2^k - 1 - k$.
     - $\ell \neq \ell_0, p_\ell = 0$: $0$ (if $z_\ell = 0$) or $z_\ell - 1 \ge 0$ (if $z_\ell \ge 1$).
     - $\ell \neq \ell_0, p_\ell \ge 1$: no $C_4 \implies p_\ell = 1$; if $z_\ell = 0$ then $0$; if $z_\ell \ge 1$ then $z_\ell - 2 \ge -z_\ell$. No $C_4$ and no $C_6$ ensure the sets $\ell \cap N$ over such lines are pairwise disjoint subsets of $N$, so their total negative contribution is $\ge -(m - k)\mathbf{1}_{k > 0}$.
   - Binomial mean of $g(k) = 2^k - 1 - k - (m-k)\mathbf{1}_{k>0}$ is $(3/2)^m - 1 - m + m 2^{-m}$, which equals $5/16 > 0$ at $m = 4$ and strictly increases for all $m \ge 4$.
   - The symmetric Walsh correction $G(u)$ cancels $g(k) - \mu_m$ identically on every $m$-subset, and choosing $\eta > 0$ small enough (using finiteness of $X$) keeps $1 + \eta(F + G) \in [3/4, 5/4]$, strictly beating $2^{-m}$ on all width-$m$ cylinders AND on all smaller tests (at least $\frac{3}{4} \cdot 2^{-(m-1)} = \frac{3}{2} 2^{-m}$).
   - **Independent computational check:** Re-verified all 621 Fourier cancellations and 110,538 width-4 cylinders on $q = 3$ via `verify.py`, plus independently verified 4,022 width-5 cylinders on $q = 3$ (min gain $= 7/4 = \mu_5$), exact saturation of all 1,375 nonconstant Fourier coefficients on $q = 5$, and 1,776 width-4 cylinders on $q = 5$ (all $\ge 5/16$).
4. **§2.4 (Moment-curve lines $C_q$ in $\mathbb{F}_q^3$, prime $q \ge 3$, lines 118–137):**
   - Linearity + no triangles (Vandermonde determinant on $(1, t, t^2)$) + parallel disjoint lines $\implies \mathrm{CD}^*(C_q) = 3$ exactly.
   - Fourier variance bound $\mathbb{E}_\ell[(a_\ell - s)^2] \le \frac{2}{q} s(1-s)$: exact (each nonzero $v \in \mathbb{F}_q^3$ has $\le 2$ roots $t \in \mathbb{F}_q$ to $v_1 + v_2 t + v_3 t^2 = 0$).
   - Single-draw success $(1+Z)/2$ with $Z = (a_\ell - s)/(1 - q^{-2})$: exact, and $\mathbb{E}[Z^2] \le \frac{1}{2q(1 - q^{-2})^2} \le \frac{81}{128 q} < \frac{1}{q}$ for all $q \ge 3$.
   - Yields $K_{1/4,1/4} \ge 3q/16$, $R^\to_{1/3} = \Omega(\log q)$, $K_{1/4,1/4}^{\mathrm{prop}} \ge 3q^3/4$, and $W_m(C_q) \ge \frac{2^m}{1 + (2^m - 1 - m)/q} \to 2^m$ for every $m$.
   - The scoping caveat (refuting uniform polynomial $P_3(m)$ and any $\mathrm{PRDim} \le f(\mathrm{CD}^*)$ bound, while noting class-dependent $A_C(1+m)^{f(\mathrm{CD}^*)}$ remains open and $\bigsqcup_q C_q$ has $\mathrm{CD}^* = \infty$) is mathematically impeccable.

---

## 3. Audit of Result #3 — Gaussian Proper Floor & Proper-vs-Improper Pareto Tradeoff (Sections 3 & 4)

### 3A. Section 3 — Gaussian Iterative Refinement Lemma (lines 138–161)
**Claim:** For any finite class with $n_X$ effective columns and proper fractional cover $M = M_a^{\mathrm{prop}}$ ($0 < a < 1/2$, $\gamma = 1 - 2a$), $\ln n_X = O(M / \gamma^2)$, improving Paper 5's proper floor from $\log_2 L - 2\log_2\log_2 L - O_a(1)$ to
$$\log_2 M \ge \log_2 L - \log_2(1 + \log_2 L) - O_a(1).$$

- **Line-by-line verification:**
  1. Minimax on the compact convex set $P_M = \{p \in \Delta(C) : p \le M\mu\}$ yields $p_c \in P_M$ with $c(x)\sum_j p_c(j) j(x) \ge \gamma$ for all $x \in X_{\mathrm{eff}}$.
  2. Embedding on $S = \{j : \mu_j > 0\}$: $\|v_x\|_2 = 1$, $\|w_c\|_2^2 \le M$, $c(x)\langle w_c, v_x \rangle \ge \gamma$, and $\|v_x - v_{x'}\|_2 \ge 2/\sqrt{M}$ for $x \neq x'$. Note $w_c \neq 0$ since $\sum_{j \in S} p_c(j) = 1$, so sign ties have probability $0$.
  3. At step $t$ with $\sigma_t^2 = \frac{\gamma^2}{2M(t\ln 4 + \ln 8)}$, conditioning on $\|z_{t-1} - v_x\|_2^2 \le 4^{1-t}$ and shifting $Y_t \mapsto (v_x - z_{t-1}) + Y_t$ gives per-coordinate sign error $\le \exp(-\gamma^2/(2\sigma_t^2 M)) = 4^{-t}/8$, expected squared error $\le 4^{-t}/2$, and Markov success $\ge 1/2$.
  4. Radon-Nikodym change of measure: $\mathbb{E}_{P_0}[(dP_b/dP_0)^2] = \exp(\|b\|^2/\sigma_t^2)$, so Cauchy-Schwarz gives $P_0(E_t(x) \mid E_1(x) \cap \dots \cap E_{t-1}(x)) \ge \frac{1}{4}\exp(-4^{1-t}/\sigma_t^2)$.
  5. Over $T = 1 + \lceil \log_4 M \rceil$ steps: $\sum_{t=1}^\infty (t\ln 4 + \ln 8) 4^{1-t} = \frac{68}{9}\ln 2 \approx 5.237$, and $4^{-T} \ge \frac{1}{16M} = \exp(-O(M/\gamma^2))$, yielding explicit bound $\ln n_X \le 13.3 M / \gamma^2$.
  6. Final radius is $2^{-T} \le \frac{1}{2\sqrt{M}}$, so $2 \cdot 2^{-T} \le \frac{1}{\sqrt{M}} < \frac{2}{\sqrt{M}} \le \|v_x - v_{x'}\|_2$: the events $\{E_T(x)\}_{x \in X_{\mathrm{eff}}}$ are strictly pairwise disjoint!
  7. Combining with $d = O_a(\log M)$ and Sauer-Shelah $|C| \le (n_X + 1)^d$ gives $L \le O_a(M \log M)$, whose inversion (splitting at $M \lessgtr L$) gives $\log M \ge \log L - \log(1 + \log L) - O_a(1)$. The infinite-class projection argument (projecting the *entire* class $C$ onto distinguishing coordinates of $N$ rows to preserve properness of $\mu|_{X_0}$) is completely rigorous.
- **Numerical verification:** Checked on both `POINT_8` (with Monte Carlo validation of shifted step-$t$ success) and a genuinely mixed-prior affine helper class over $\mathbb{F}_5$ ($n_X = 25, M = 25$).

### 3B. Section 4 — Proper-vs-Improper Tradeoff & Matching Construction (lines 163–183)
**Claim:** For all classes of size $N \ge 2$ ($L = \log_2 N$), $I \le P \lesssim L$ and $I \gtrsim 1 + \log_2^+(L/P)$; conversely, for every $N \ge 2$ and every real $1 \le i \le p \le L$, there is a class of exact size $N$ achieving $I = \Theta(i + \log_2(L/p))$ and $P = \Theta(p + \log_2(L/p))$ simultaneously for PRDim and pure-DP sample complexity.

- **Necessary lower bound (lines 165–171):** Checked every constant. $d = O(I)$, $d^* \le 4U = 2^{O(I)}$ via coordinate orthogonality, random subsampling of $s = \lceil 3M \ln n_X \rceil$ rows kills all column collisions ($n_X^2 e^{-s/M} \le 1/n_X < 1$ for $n_X \ge 2$), giving $n_X \le (s+1)^{d^*}$, $u = \log_2 n_X \le d^* \log_2(5Mu) \implies u = O(d^* \log(10Md^*))$, hence $L \le d(u+1) \le P \cdot 2^{O(I)}$.
- **Matching construction (lines 173–181):** Verified all three regimes ($L < 512$; $L \ge 512, p \ge L/512$; $L \ge 512, 1 \le p < L/512$) and tested boundary grids across $L \in [512, 10^6]$:
  - Code existence in Case 3: $T = \lceil 4L/\lceil p \rceil \rceil$, $B = 2^{128\lceil p \rceil}$; pairwise violation probability $\le 2^T B^{-T/16} = 2^{T(1 - 8\lceil p \rceil)} \le 2^{-7T\lceil p \rceil} \le 2^{-28L} \ll N^{-2}$.
  - Exact cardinality $N$: $TB \le 5L 2^{L/2}$ (since $\lceil p \rceil \le 2p < L/256$), total reserved + distinct helpers $< N$ for all $L \ge 512$, and Block 3 provides $N$ singletons so padding to exact size $N$ never runs short even if some helpers coincide with singletons.
  - Proper cost $P$: deterministic proper $(1/16)$-cover of log size $O(p + \log(L/p))$ via reserved rows + helpers (giving both PRDim and pure-DP sample upper bounds with no proper boosting); lower bound $\Omega(p + \log(L/p))$ via Block 2's $2^{\lfloor p \rfloor}$ isolated points plus §3's $\Omega(\log L)$ floor (noting $p + \log L \asymp p + \log(L/p)$ since $\log p \le p$).
  - Improper cost $I$: upper bound $O(i + \log(L/p))$ via 2-bit type tag + $b$ cube bits or $\lceil \log_2 T \rceil$ position + constant-range public hash; lower bound $\Omega(i + \log(L/p))$ via Block 1 shattering ($\Omega(i)$) plus non-circular bootstrapping of the universal necessary inequality $v = \log(L/p) \le C_0 I + \log(P/p) \le C_0 I + O(1) + \log(1+v) \implies I = \Omega(1 + v)$.

---

## 4. Audit of Section 5 & `verify.py`

- **Rational lines (lines 190–198):** Checked the integer shear $(a, b) \mapsto (a + t, b - xt)$ with $t = \Delta / (x' - x)$, $\Delta = k!$, $A = k^2\Delta$, $B = k^3\Delta$: $d_{\mathrm{TV}} \le 2/k^2$, factor-of-2 for $[-1,1]$-valued products yields $|\mathbb{E}[\Delta_x \Delta_{x'}]| \le 4/k^2$, hence $\mathbb{E}[Z^2] \le 1/k + 4/k^2$, giving $\Omega(\log n)$ even for interactive 2-way protocols via rectangle decomposition. The prime-modulus $O(\log n)$ one-way upper bound and self-contained Chebyshev bound $\pi(2s^3) \ge s$ both check out (verified computationally for $s \in \{1, 2, 3, 5, 10, 20, 50\}$).
- **`verify.py` execution:** Ran `python3 verify.py` cleanly (exit code 0, all exact `Fraction` assertions pass: 621 vanishing Fourier coefficients, 110,538 width-4 cylinders $\ge 5/16$, exact $K_{1/4,1/4}$ on 8 small classes, integer shear, and 289 $\mathbb{F}_{17}$ affine codewords). Also adversarially tested `verify.exact_K` on 200 random `(C, proper)` instances at $n = 4$ — 0 failures (reflecting König's theorem on the bipartite 4-cube).

---

## 5. Minor Expositional Nits (Non-Blocking)

1. **Line 96 (§2.2):** *"succeeds on all $m$ tests"* should read *"succeeds on all $m$ coordinates of a size-$m$ test"* for precision.
2. **Line 46 (§1):** The ultrafilter/bisection compactness paragraph is valid but very terse; naming the ambient compact product $[0,1]^{\mathcal{A}}$ explicitly would improve readability for STOC/COLT referees.
3. **Line 98 (§2.2):** Noting that setting the hash range to $[21]$ in §2.2 directly yields a $15$-bit $R^\to_{1/3}$ protocol (extending to infinite classes via §1 compactness) gives a far tighter explicit constant than passing through $m = 62$ in §1.
4. **Line 154 (§3):** Explicitly writing out that the prefactor $4^{-T} \ge \frac{1}{16M} = \exp(-O(M/\gamma^2))$ is absorbed alongside the convergent series $\sum_{t \ge 1}(t\ln 4 + \ln 8)4^{1-t} = \frac{68}{9}\ln 2$ makes the constant tracking immediate.
5. **Line 173 (§4):** Absorbing $L < 512$ into the universal $\Theta(\cdot)$ constants is valid asymptotically but introduces a universal constant factor of $\gtrsim 512$ in Result #3's realization theorem; worth acknowledging if explicit constants are ever desired.

---

## 6. File Integrity Verification

- `SOLUTION.md` SHA-256 unchanged: `aefd04c8d416783c05357efbb7617ffa4b6a88803a29ab343a57c2b5b586a0a5`
- `verify.py` SHA-256 unchanged: `f90661411559095f6ecc561b92487080fcca3f82c532f0af730952dc0e30ca51`
- Independent adversarial test script run in `/tmp/referee_neon_adversarial.py`: all 7 test suites passed.
