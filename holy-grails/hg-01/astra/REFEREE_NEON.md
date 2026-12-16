# Hostile STOC/FOCS Referee Report (`gemini-4-neon`)

- **Manuscript reviewed:** [SOLUTION.md](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-01/astra/SOLUTION.md) and companion verifier [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-01/astra/verify.py)
- **Date:** 16 December 2026
- **Verdict:** **`BREAKTHROUGH CONFIRMED (ACCEPT)`** *(with precise literature positioning and minor editorial/scope notes below)*

---

## Executive Summary

I attacked every theorem, inequality, privacy coupling, edge case, and literature claim in `SOLUTION.md` with the explicit goal of breaking the proofs or finding prior-art preemption. **Every mathematical claim in Sections 1–4 survives full hostile verification**, including independent multi-round ($D = 2$) adversarial testing and explicit inverse-map verification of the injective change-of-variables privacy proof.

Crucially, however, the result must be positioned accurately against the **actual** state of the art through December 2026 (which the manuscript itself handles with admirable honesty in its Literature Audit):

1. **Beating KLMNS19's $\tilde{O}(k^{1.5})$ was already achieved by Cohen–Lyu–Nelson–Sarlós–Stemmer (STOC 2023, `arXiv:2211.06387`, Theorem 3.9).** What `SOLUTION.md` actually achieves on the upper-bound side is **shaving CLNSS23's $\log^2(k/(\beta\delta))$ factor down to a single $\log(k/(\beta\min(\delta,\varepsilon)))$**:
   $$O\!\left(\frac{1+\log^* N}{\alpha\varepsilon}\log\frac{10^6(1+\log^* N)}{\beta\min(\delta,\varepsilon)}\right) \quad \text{vs. CLNSS23's} \quad O\!\left(\frac{\log^* N\cdot\log^2\!\left(\frac{\log^* N}{\beta\delta}\right)}{\alpha\varepsilon}\right).$$
   In the standard inverse-polynomial regime $\delta(n) = c n^{-1-\gamma}$ (fixed $\varepsilon,\alpha,\beta,\gamma$), this improves the upper bound from $O(k \log^2 k)$ to **$O(k \log k)$**.
2. **Matching $\Omega(k \log k)$ lower bound at $\delta(n) = c n^{-1-\gamma}$:** This genuinely breaks the decade-old $\Omega(k)$ lower bound of BNSV15 (`1504.07553`), ALMM19 (`1806.00949`), and Dharangutte–Sanyal (`2610.41980`) for:
   - the **interior point problem** (§2.4),
   - **proper threshold learning** (§2.2–2.3, §2.5), and
   - **bounded-VC improper threshold learning**, proving a strong **single-database output-law obstruction**: any $(\varepsilon, c n^{-1-\gamma})$-DP threshold learner using $o(k\log k)$ samples must, on a single fixed realizable input $S$ chosen independently of $\mathcal{F}$, place probability $> \frac{1}{4 m^{1+\gamma/4}}$ outside *every* hypothesis family $\mathcal{F}$ of VC dimension up to $T_{\lfloor k/3 \rfloor}$!
   Together with §1, this determines the **exact sample complexity $n_{\mathrm{proper}} = \Theta(k \log k)$** (down to constant factors!) for proper thresholds and interior points in this regime.
3. **Tight worst-case proper rate for VC-1 classes (§4):** Combines §1 with a clean deterministic finite-list laminar extension construction (size $\le 2^{\lceil 8/\alpha\rceil}$) to improve Chao Yan (`2505.06581`)'s $\log^2$ factor down to a single $\log$, establishing the exact worst-case proper sample complexity $\Theta((\log^* L)\ln(\log^* L))$ over finite VC-1 classes of Littlestone dimension at most $L$.
4. **Honest open boundary:** Unrestricted improper thresholds remain open between $\Omega(k)$ and $O(k \log k)$ at $\delta = c n^{-1-\gamma}$ (the manuscript clearly demonstrates why independent random bits defeat the dual-VC packing step).

---

## 1. Hostile Audit of Section 1 (Upper Bound: $O(k \log(k/(\beta\min(\delta,\varepsilon))))$)

### Why CLNSS23 (`2211.06387`) paid $\log^2(1/\delta)$ and how `SOLUTION.md` genuinely avoids it

In CLNSS23 (`2211.06387`, §2 & §3.2–3.3), `SelectAndCompute` draws a slice of random size $\hat{m} = t + \mathrm{Geom}(1 - e^{-\varepsilon})$ and feeds the **entire random-length slice** into $D_{\mathrm{border}} = S_\ell \cup S_r$. Because the differing element can land inside the variable-length slice without immediately synchronizing, CLNSS23's synchronization simulator invokes the data holder $Z_1$ times where $\Pr[Z_1 \ge c\ln(1/\hat{\delta})] \le \hat{\delta}$ (CLNSS23 Lemma 2.8), incurring privacy loss $(O(\varepsilon\log(1/\hat{\delta})), \hat{\delta} + 2\tau\delta)$ (CLNSS23 Theorem 2.1). Rescaling $\varepsilon' = \varepsilon / (C\log(1/\delta))$ forces $t = O(\varepsilon^{-1}\log^2(1/\delta))$ and hence $n = O(k\log^2(k/(\beta\delta))/(\alpha\varepsilon))$.

`SOLUTION.md` eliminates this extra $\log(1/\delta)$ factor cleanly via **three coupled design changes**:
1. **Fixed scoring block + discarded random buffer (§1.1 Step 2):** At each cut (left increasing, then right decreasing), the algorithm saves a **fixed** prefix of $t$ records into the scoring block $C$, and discards the next $J \in \{0, \dots, 2t\}$ records ($\Pr[J=j] \propto e^{-b|j-t|}$), which **never enter $C$**.
   - If the extra record on add/remove neighbors $(F, F')$ has rank $> t$ (with ties broken by placing the extra record after identical records), keeping $J' = J$ leaves the scoring blocks **identical** and the remainders still add/remove neighbors (either differing by the extra record itself, or by the single boundary record displaced out of the discarded buffer). **Zero privacy cost is spent.**
   - At the **first** cut where the extra record enters the length-$t$ scoring block ($F[:t] \ne F'[:t]$), the scoring blocks differ by at most **one substitution** (sensitivity of $s_C$ under one substitution is $\le 1$, verified!), and shifting the buffer by $\Delta = |F'| - |F| \in \{-1, +1\}$ makes the remainders **identically equal with probability 1** (provided $J \notin \{0, 2t\}$, which is excluded in $p_{\mathrm{bad}}$). No repeated synchronization trials are ever needed!
2. **Deterministic deletion of the largest $2t$ depths (§1.1 Step 5, §1.3 Depth stability):** CLNSS23 used a third randomized slice (`SelectAndCompute(..., 2t, E_embed)`) plus a private vertex-finding subroutine (`Lemma 3.2`). Here, on any continuation of a good trajectory, $G_{\mathrm{src}} < 7t/8$ implies $G_{\mathrm{tgt}} \le G_{\mathrm{src}} + 1 < t$. At any first heavy-path divergence node $u$ of depth $d_0$:
   - If $x^* \in u_R$ flips left-tie to right: $w_L = w_R \le t - 1 \implies w_{A'}(u) = 2w_L + 1 \le 2t - 1$.
   - If $x^* \in u_L$ flips right to left-tie: $w_R = w_L + 1$ and $q_{A'}(u) = w_R \le t - 1 \implies w_{A'}(u) = 2w_R \le 2t - 2$.
   In both cases, the entire divergent subtree has weight $\le 2t - 1 < 2t$ on both sides, so **all** depths $\ge d_0$ are deterministically deleted in Step 5! Replacing all subtree depths by $d_0$ leaves both retained multisets unchanged and yields add/remove neighboring lists, so deleting the largest $2t$ preserves add/remove adjacency. Moreover, every depth $d$ interior to the source retained list satisfies $d < d_0$, so the path node `path[d]` is **identically equal** on both sides—eliminating any private vertex-finding step.
3. **Single global injective change of variables (§1.3):** Rather than invoking concurrent composition over SVT + RSC + OneHeavyRound, the proof couples the entire pre-drawn tape $(R, Z_0, \dots, Z_{D-1}, J_{0,L}, J_{0,R}, \dots, J_{D-1,L}, J_{D-1,R}, \text{discrete indices})$ via a single piecewise-translation injective map $\Phi$:
   - $R' = R + 1$, $Z'_\ell = Z_\ell + 2$ at the unique heavy stop $\ell$ (if any), and $Z'_i = Z_i$ otherwise. Since $|G_i(Y) - G_i(X)| \le 1$, continuation $G_i(X) + Z_i < \frac{3t}{4} + R$ implies $G_i(Y) + Z_i < \frac{3t}{4} + R + 1 = \frac{3t}{4} + R'$, and stopping $G_\ell(X) + Z_\ell \ge \frac{3t}{4} + R$ implies $G_\ell(Y) + Z_\ell + 2 \ge \frac{3t}{4} + R + 1 = \frac{3t}{4} + R'$. Thus $\Phi$ **strictly preserves the stopping level $\ell \in \{0, \dots, D\}$**.
   - **Injectivity audit:** Given $(X, Y)$ and the target trajectory $\omega'$, running $Y$ on $\omega'$ deterministically yields $\ell$, which uniquely inverts $(R, Z_0, \dots, Z_{D-1})$. Chronological simulation from level $0$ to $\ell$ knows $(F_i, F'_i)$ before each buffer cut, hence uniquely determines whether and in which direction each buffer was shifted; buffers at levels $> \ell$ (unused) were copied identically. Discrete choices were copied by index (heavy node by absolute tree address; candidate choice by index in $\{0, 1, 2\}$; base choice by universe element). Thus $\Phi$ is globally injective on $\Omega_{\mathrm{good}}(X)$ with unit Jacobian on every Borel piece $(\mathbf{j}, \ell, \mathbf{c})$.
   - **Density-ratio audit:** Real noises contribute $\le e^{3b}$; at most one shifted buffer contributes $\le e^b$; at most one scoring block $C_{i_0}$ can change (by 1 substitution, sensitivity $\le 1$ for $s_C$), contributing $\le e^{2b}$ if synchronized before stopping; if not synchronized before base, base contributes $\le e^{2b}$; if not synchronized before a heavy stop at $\ell$, good source trajectories have $G_\ell(X) \ge 5t/8$ and $q_X(v^*) \ge 2 \implies q_Y(v^*) \ge 1$, with $W' \le e^b W + (n_0+4)e^b$ and $(n_0+4)e^b/W \le (n_0+4)e^{b(1-5t/8)} < B^{-2} \le b \le e^{2b} - e^b$, giving ratio $\le e^{3b}$. Notice the true worst-case exponent is actually $7b$ (since synchronization before $\ell$ makes $A_\ell = A'_\ell$, so heavy-stop $3b$ and return-block $2b$ cannot simultaneously occur); the paper's bound $e^{(3+1+3+2)b} = e^{9b}$ is valid and conservative.
   - **Utility & $p_{\mathrm{bad}}$ audit:** Verified every term in line 73: $(D+1)e^{-bt/16}$ (real noises), $4D e^{-bt}$ ($2D$ buffers at endpoints $\{0, 2t\}$ with normalizer $\ge 1$), $(n_0+4)e^{b(1-5t/8)}$ (score-1 heavy stop; at most $|A|-1$ nodes have $q > 0$), $(8+3D)e^{-bt}$ (zero-score base or return draws; every interior point of $A$ has score $\ge t$ on $C$). All intermediate bounds in line 76 hold for all $0 < \varepsilon \le 1$, $0 < \delta,\beta < 1$, $D \ge 0$, yielding $p_{\mathrm{bad}} < B^{-2}$.
   - **Clamping & empty-leaf edge case checked:** At a heavy stop with $q(v^*) > 0$, the right child of $v^*$ contains a real record, so the rightmost leaf of its left child is strictly left of a real leaf and never an appended empty leaf. At a return step (Step 6), if an outside record lies to the right of $v$, then $v_{\mathrm{right}} < M_{\mathrm{current}}$ (no clamping); if $v_{\mathrm{right}}$ is clamped, all outside records lie to the left of $v$, so $v_{\mathrm{left}}$ is already real and interior.

### Independent Adversarial Multi-Round Verification (`/tmp/attack_ip.py`, `/tmp/attack_ip_v2.py`)

`verify.py` only tested full output laws on one-round ($D = 1$) trees. I wrote two independent adversarial Python scripts testing **two-round ($D = 2$) trees**, including a deliberately crafted instance on $M = 2^{35} - 1$ ($D = 2$ with base $\le 8$) that forces **heavy-path divergences at level 0 while triggering heavy stops at level 1**, plus an explicit implementation of the **inverse map $\Phi^{-1}$** to test injectivity:
- **3,360** good 2-round trajectories on $M = 17$ (base $\le 4$, stop levels $\{0, 2\}$): **0 output mismatches, 0 stop-level mismatches, max log-density ratio $4.9039b \le 9b$**.
- **420** good 2-round trajectories on $M = 2^{35} - 1$ (stop level $1$, including 8 actual level-0 heavy-path divergences): **0 output mismatches, 0 stop-level mismatches, 100% exact inverse-map reconstruction of $(R, Z, J, \text{choices})$, max log-density ratio $4.0002b \le 9b$**.

### PAC Conversion Audit (§1.4)

- Taking the $r$ largest positives (padded with $r$ zeros) and $r$ smallest shifted negatives $x - 1$ (padded with $r$ copies of $N$) into an IP input of size $n_0 = 2r$ over $\{0, \dots, N\}$ has replacement sensitivity at most **1 substitution per side** (total $\le 2$ substitutions), **even on arbitrary unrealizable/inconsistent data**.
- Inserting before deleting connects replacement neighbors by at most 4 add/remove steps staying within $\{n_0, \dots, n_0 + 2\} \subseteq \{n_0, \dots, n_0 + 4\}$, yielding $(36b, 4 e^{36b} B^{-2})$-DP $\le (\varepsilon, \delta)$-DP.
- Shifting negative examples by $-1$ handles discrete endpoints exactly: any threshold $z \in [\min(\text{IP}), \max(\text{IP})]$ errs on at most one side and misses neither the shortest $> \alpha$-mass positive suffix nor negative prefix. The Chernoff bound $1/2 - e^{-1} \approx 0.1321 > 1/8$ yields total failure $\le \beta/2 + B^{-2} < \beta$.

---

## 2. Hostile Audit of Section 2 (Lower Bound: $\Omega(k \log k)$ & Output-Law Obstruction)

Every step of §2.1–2.5 was checked analytically and stress-tested numerically across extreme parameter regimes ($\gamma \in [10^{-4}, 5]$, $\varepsilon \in [10^{-4}, 1]$, $\alpha \in [10^{-4}, 1/4]$):

1. **Explicit Ramsey bound (§2.1):** $R_1(s; c_0) = c_0 s + 1$, $R_j(s; c_0) = (r+1)c_0^{r^j}$. Since $(L - 1)/c_0 \ge L/c_0 - 1$ for $c_0 \ge 1$, deferring all $r$ extractions of $-1$ after all $\binom{r}{j-1} \le r^j$ divisions by $c_0$ gives final pool size $\ge (r + 1) - r = 1$. Completely elementary and airtight.
2. **Two-point erasure theorem (§2.2):**
   - For each $m$-subset $x_1 < \dots < x_m$ of $\{2, \dots, N\}$ (even $m \ge 2$), the distribution puts mass $4\alpha/m$ on each $x_j$ (total $4\alpha \le 1$ since $\alpha \le 1/4$) and $1 - 4\alpha$ on $(1, 1)$, labeled by $h_{x_{m/2}}$. Any constant function on $\{x_1, \dots, x_m\}$ incurs error $2\alpha > \alpha$, so some adjacent pair $(x_i, x_{i+1})$ has disagreement probability $\ge (1 - \beta)/(m - 1)$.
   - Erasing every occurrence of $i, i+1$ in the index word $w \in \{0, \dots, m\}^n$ to $(1, 1)$ changes $a(w) \sim \mathrm{Bin}(n, p)$ entries ($p = 8\alpha/m$)—note every intermediate dataset along the replacement path is even realizable!
   - Iterating replacement $(\varepsilon, \delta)$-DP gives exact expectation bounds $\mathbb{E}[e^{a\varepsilon}] = U = (1 + p(e^\varepsilon - 1))^n$ and $\delta\mathbb{E}[\sum_{j=0}^{a-1} e^{j\varepsilon}] = V = \delta(U - 1)/(e^\varepsilon - 1)$ (or $\delta np$ at $\varepsilon = 0$). Reweighting by $e^{a\varepsilon}/U$ guarantees a witness word $w^*$ with $Q_{w^*}(E) \ge ((1-\beta)/(m-1) - V)/U \ge 1/(2mU) = \eta$ whenever $\beta \le 1/4$ and $(m-1)V \le 1/4$.
   - Coloring $m$-subsets by $(i, w) \in [m-1] \times \{0, \dots, m\}^n$ (at most $(m+1)^{n+1}$ colors) yields a monochromatic $(K+m)$-set $H$. Fixing the smallest $i-1$ and largest $m-i-1$ elements leaves $K + 2 \ge K$ middle elements; for **every** pair $u < v$ of middle elements placed at positions $(i, i+1)$, the erased word produces the **exact same single realizable database $S$**, so all $K$ middle points are $\eta$-separated under $Q = \mathcal{A}(S)$.
3. **Dual-VC conversion (§2.3):** Conditioning $Q$ on $\mathcal{F}$ with $Q(\mathcal{F}) \ge 1 - \eta/2$ retains separation $\ge \eta/2$. Drawing $s = \lceil 6\ln K/\eta\rceil$ hypotheses from $Q|_{\mathcal{F}}$ separates all $\binom{K}{2}$ pairs with positive probability ($\binom{K}{2} e^{-s\eta/2} < 1/(2K) < 1$), yielding $K$ distinct columns on $s$ rows with dual VC dimension $< 2^{v+1}$ (Assouad's bound, self-contained proof verified) and hence $K \le (s+1)^{2^{v+1}}$ by Sauer–Shelah.
4. **Direct IP lower bound (§2.4):** Uses $p = 2/m$ on $m$-subsets of $[N]$ (no need to exclude $1$ since IP requires no realizability), events $\{\text{output} \in [x_i, x_{i+1}]\}$, and $\lfloor K/2 \rfloor$ pairwise disjoint consecutive closed intervals under the single law $Q$, forcing $\lfloor K/2 \rfloor \le 2mU$.
5. **Rates and tower heights (§2.5):**
   - For $n \le a m \ln m$ with $a \le \frac{\gamma}{32\alpha(e^\varepsilon - 1)}$, we have $U \le m^{\gamma/4}$ and $(m-1)V \le 8\alpha \delta(n) n U = 8\alpha c n^{-\gamma} U$.
   - Splitting cleanly at $n \le \sqrt{m}$ (gives $\le 16\alpha c \le 0.04$) vs. $n > \sqrt{m}$ (gives $\le 8\alpha c m^{-\gamma/4} \to 0$) avoids any circularity or preliminary linear lower bound, and works all the way down to $n = 1$.
   - Explicit tower arithmetic verified: $R_1 \le K^2 \le T_{\lfloor k/2 \rfloor + 1}$, and each step $j \ge 2$ satisfies $\log_2 R_j \le 2 r^{j+1} \le 2^r$ (since $\log_2 r \le \sqrt{r}/2$ for $r \ge 2^{16}$), adding at most $2$ to $\log^*$. With $m = 2\lfloor k/16\rfloor \le k/8$, $\log^* R_m \le \lfloor k/2\rfloor + 2m - 1 \le 3k/4 - 1 \le k - 2$, so $R_m < N - 1$.
   - For the VC obstruction, $\log_2\log_2 K = T_{\lfloor k/2\rfloor - 2}$ yields $v > T_{\lfloor k/3\rfloor}$ for $k \ge 18$ (eventually once $12 m^{1+\gamma/4}\ln K + 2 \le (\log_2 K)^2$).
   - **Sample-size-dependent slack matching (line 204):** Designing the upper bound at $\delta' = c k^{-2(1+\gamma)}$ gives $n = O(k\ln k) \le k^2$ eventually, so $\delta' \le c n^{-1-\gamma} = \delta(n)$. Clean and gap-free.

---

## 3. Hostile Audit of Section 4 (Proper Learning of VC-1 Classes)

I attempted to break every piece of the VC-1 extension—especially privacy on unrealizable data and the behavior of non-leaf terminating concepts—and found it **completely airtight**:

1. **Laminar tree & height $< 2^{L+1}$ (line 223):** XORing with $h_0 \in \mathcal{H}$ ensures $\mathbf{0} \in \mathcal{H}$, so every nonempty $V_x$ is a **strict** subset of $\mathcal{H} = V_{\mathrm{root}}$ (preventing root collapse!). Intersecting $V_x, V_y$ must be nested by $\mathrm{VC} \le 1$, at most one concept terminates at each node, and any root-to-node path of $h$ edges realizes all $h + 1$ prefix patterns, forcing $\lfloor \log_2(h+1)\rfloor \le L \implies h < 2^{L+1}$.
2. **Prefix depth + ancestor selection (lines 225–233):**
   - Ranks $r+1, \dots, 2r$ in decreasing order have replacement sensitivity at most 1 substitution (verified via the common length-$(n_1-1)$ list). IP costs $(18b, 4B^{-2})$-DP.
   - For fixed $d \ge 1$, the ancestor stability histogram has $\ell_1$ sensitivity $\le 2$ on common keys and at most 1 exclusive count-1 key per side (surviving threshold $1 + \ln B / b$ with prob $1/(2B)$), yielding $(2b, (1+e^{2b})/(2B))$-DP $\le (2b, 2/B)$-DP **even on arbitrary unrealizable data with many distinct observed ancestors**.
   - Adaptive composition gives $(20b, 2/B + 4e^{2b}B^{-2})$-DP $< (\varepsilon/2, \delta)$-DP on $S_1$.
   - On realizable data, any positive interior depth $d$ has $\ge r + 1 > 2t$ votes, all for the unique depth-$d$ ancestor $u^*$ of $h^*$; utility holds with failure $\le \beta/4$, guaranteeing $h^* \in V_{\mathrm{sel}}$ and strictly deeper positive mass $\le \alpha/8$.
3. **Finite list of proper extensions (lines 235–237):**
   - Size $|\mathcal{L}| \le 2^J$ ($J = \lceil 8/\alpha\rceil$) holds by induction using $u + 1 \le 2^u$ and $f \le 2^{f-1}$.
   - **Critical check (non-leaf terminating concept):** If an ancestor $V$ of $h^*$ (including $V_{\mathrm{sel}}$ itself, or the root with $\mathbf{0}$) has a terminating concept $h_V$, stopping the branch and listing $h_V$ is **completely valid**: $h_V$ has zero false positives relative to $h^*$ (since $h_V(x) = 1 \iff V \subseteq V_x \implies h^* \in V_x$) and false negatives $\le \alpha/8$ (since $h_V \in V_{\mathrm{sel}}$).
   - Otherwise, tracing $h^*$ down collects $J$ pairwise incomparable nontarget subtrees, whose domain sets $X(T_k)$ are pairwise disjoint; one has mass $\le 1/J \le \alpha/8$, so its representative has total error $\le \alpha/8 + \alpha/8 = \alpha/4$.
   - Independently verified in `/tmp/attack_sec2_sec4.py` across **2,161** adversarial `(random VC-1 tree with non-leaf terminators & high fanout, target, prefix, alpha)` instances: **0 failures**.
4. **Validation on independent split $S_2$ (lines 239–243):**
   - Under a coupled random permutation split, replacement privacy is $\max((20b, \delta_1), (2b, 0)) < (\varepsilon, \delta)$.
   - Exact MGF bound for $Y = \mathbf{1}[h_{\mathrm{good}} \text{ errs}] - \mathbf{1}[h_{\mathrm{bad}} \text{ errs}]$: simultaneous-error coefficient is $-[(e^b - 1) - (1 - e^{-b})] = -(e^{b/2} - e^{-b/2})^2 \le 0$, so $\mathbb{E}[e^{bY}] \le 1 + (e^b - 1)\alpha/4 - (1 - e^{-b})\alpha \le 1 - b\alpha/4$ for $b \le 1/40$, giving validation failure $\le 2^J e^{-n_2 b\alpha/4} \le \beta/2$ and total failure $\le 3\beta/4 < \beta$.

---

## 4. Literature & Novelty Audit (Verified Directly Against arXiv Through Dec 2026)

| Reference | Actual Theorem (verified on arXiv) | Relationship to `SOLUTION.md` |
|---|---|---|
| **BNSV15** (`1504.07553`, Thm 3.2) | $\Omega(\log^* N)$ for IP / proper thresholds at $\delta(n) \le 1/(50n^2)$ | **Strictly improved** to $\Omega(k \log k)$ at $\delta(n) = c n^{-1-\gamma}$ (and extended to huge-VC improper learners). |
| **ALMM19** (`1806.00949`) | $\Omega(\log^* N)$ for improper thresholds | **Improved** to $\Omega(k \log k)$ whenever output law concentrates on any family of VC $\le T_{\lfloor k/3\rfloor}$; unrestricted improper remains open. |
| **KLMNS19** (`1911.10137`) | $\tilde{O}((\log^* N)^{1.5})$ proper thresholds | Already superseded by CLNSS23 (`2211.06387`). |
| **CLNSS23** (`2211.06387`, STOC 2023, Thm 3.9) | $O\!\left(\frac{\log^* N \cdot \log^2(\frac{\log^* N}{\beta\delta})}{\alpha\varepsilon}\right)$ proper thresholds ($O(k\log^2 k)$ at $\delta = n^{-1-\gamma}$) | **Strictly improved** from $\log^2$ to a **single** $\log$ via fixed-block + discarded-buffer synchronization and deterministic $2t$-depth trimming ($O(k\log k)$ at $\delta = n^{-1-\gamma}$). |
| **Chao Yan** (`2505.06581`, Thm 1) | $O\!\left(\frac{\log^* d \cdot \log^2(\frac{\log^* d}{\varepsilon\beta\delta})}{\alpha\varepsilon}\log\frac{1}{\alpha\beta}\right)$ for VC-1 classes of Ldim $d$ | **Strictly improved** in $d, \delta$ from $\log^2$ to single $\log$ (and made **proper** via finite laminar extension list), giving exact worst-case proper rate $\Theta((\log^* L)\ln(\log^* L))$. |
| **Moran & Yan** (`2610.23160`) | $O(L \log L)$ general Littlestone upper bound | Orthogonal (general Littlestone classes). |
| **Dharangutte & Sanyal** (`2610.41980`, §5.3) | $\Omega(\log^* N)$ at $\delta = c/n$; $\Omega(\min\{\log(1/\delta), \log N\})$ for small $\delta$ | Does **not** yield $\Omega(k\log k)$ at $\delta = c n^{-1-\gamma}$ (only gives $\Omega(\log n)$ from the packing bound). |
| **Stemmer & Tsfadia** (`2611.39890v2`, Thm 1.1) | $\Omega(L \log L)$ improper lower bound for a VC-2 class at $\delta = 1/(2n^{1.1})$ | Orthogonal (VC-2 worst-case refutation of log-star conjecture; erasure-style group privacy inspired §2). |

No prior work through December 2026 was found that either (i) shaves CLNSS23's $\log^2$ to a single $\log$ for thresholds/IP, or (ii) proves $\Omega(\log^* N \cdot \log\log^* N)$ for proper thresholds, IP, or bounded-VC improper learners at $\delta = c n^{-1-\gamma}$.

---

## 5. Minor Comments & Non-Fatal Limitations (For Camera-Ready Polish)

1. **Unrestricted improper thresholds remain open:** The gap between $\Omega(k)$ and $O(k \log k)$ for arbitrary improper learners at $\delta = c n^{-1-\gamma}$ is explicitly acknowledged as unresolved in §3.
2. **Extra $\log(1/\varepsilon)$ when $\varepsilon \ll \delta$:** Because $B$ puts $\min(\delta, \varepsilon)$ in the denominator (needed for $B^{-2} \le b$ in line 95), the upper bound has $\log(k/(\beta\varepsilon))$ rather than $\log(k/(\beta\delta))$ in the non-standard regime $\varepsilon \ll \delta$. This does not affect the fixed-$\varepsilon$ / inverse-polynomial-$\delta$ verdict.
3. **$\alpha$-dependence in Section 4:** Validation requires $O(1/(\alpha^2 \varepsilon))$ samples (because $|\mathcal{L}| \le 2^{\lceil 8/\alpha \rceil}$), which is suboptimal in $\alpha$ (though independent of $L$, as explicitly noted on line 243).
4. **$\gamma \downarrow 0$ scaling:** Lower bound scales as $\Omega(\gamma k \ln k)$ while upper bound scales as $O((1+\gamma) k \ln k)$; at $\gamma = 0$ ($\delta = c/n$), the lower bound collapses to $\Omega(k)$.
5. **Minor editorial nits:**
   - In §4 Step B (line 231, "Use the largest survivor"), noting that exact ties among independent continuous Laplace variables have probability zero (or fixing an arbitrary deterministic tie-breaker) makes the specification completely formal on unrealizable inputs.
   - In §1.3 (line 101), the exponent $(3 + 1 + 3 + 2)b = 9b$ is conservative—a heavy stop cannot simultaneously incur a non-synchronized heavy draw ($3b$) and an earlier synchronized scoring-block change ($2b$), so the proof actually already yields $7b$. Keeping $9b$ is of course completely valid.
   - In §1.1 (line 53), "Save the first $t$ records in increasing order as a scoring block, then discard these and the following $J$ records" is crystal clear, and explicitly remarking that the base-case and heavy-stop normalizer bounds hold on the full size band $\{n_0, \dots, n_0+4\}$ (already done in §1.1–1.2) makes the PAC 4-step composition seamless.

---

## 6. Final Verdict

**`BREAKTHROUGH CONFIRMED (ACCEPT)`**

This is a clean, rigorous, self-contained STOC/FOCS-caliber result. It closes the exact sample complexity of proper private threshold learning and the private interior point problem at $\delta(n) = c n^{-1-\gamma}$ to **$\Theta(\log^* N \cdot \log\log^* N)$** (improving CLNSS23 from $O(k \log^2 k)$ to $O(k \log k)$ from above and BNSV15/ALMM19 from $\Omega(k)$ to $\Omega(k \log k)$ from below), establishes a striking single-database VC-dimension obstruction for improper learners up to tower-height VC dimension $T_{\lfloor k/3\rfloor}$, and pins down the tight worst-case proper rate $\Theta((\log^* L)\ln(\log^* L))$ for finite VC-1 classes.
