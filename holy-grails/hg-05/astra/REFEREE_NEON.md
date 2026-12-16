# Hostile STOC/FOCS Referee Report: Continual Turnstile Count-Distinct (`hg-05`)

**Reviewed files (read-only, SHA-256 verified unchanged):**
- `SOLUTION.md` (`f41dc14501993092bcba4c8123862a537cbae56d6f7342539322695747f7c5ac`)
- `verify.py` (`74fc8d9fe17705cec8b1e54d3bf8f8e12c0f6e3d1ba07f9fde649eb2f135f0a5`)

**Overall Verdict:** **`BREAKTHROUGH CONFIRMED (ACCEPT)`** *(with one minor arithmetic erratum in Section 6's self-contained reproof of the known lower bound; the main $\widetilde{O}(\sqrt{n/\varepsilon} + 1/\varepsilon)$ fixed-universe and $\widetilde{O}(\min\{T, T^{1/4}\varepsilon^{-3/4}\})$ arbitrary-universe upper bounds are completely airtight).*

---

## 1. Executive Summary

I approached this manuscript with maximum skepticism, actively searching for a fatal flaw in privacy sensitivity, null-response leakage, tree-depth composition, slot reassignment, online causality, or worst-case utility on JRSS23 / Hadamard / Paper-8 streams.

**The $\widetilde{O}(\min\{T, T^{1/4}\varepsilon^{-3/4}\})$ upper bound SURVIVED every mathematical and adversarial computational attack.**

The proof is genuinely remarkable in its simplicity, conceptual clarity, and mathematical rigor. Its core insight resolves the fundamental tension in continual turnstile distinct counting via three interlocking mechanisms:
1. **Shift-equivariant Hilbert embedding (Section 2):** Representing each integer counter $c \in [-T, T]$ as a unit vector $e_c$ on the cyclic dyadic space over $\mathbb{Z}_N$ ($N = 2^{\lceil \log_2(2T+1)\rceil}$) turns every signed count update $z$ into an **isometry** $U_z$ and turns the nonlinear presence indicator $f(c) \in \{\mathbf{1}_{c>0}, \mathbf{1}_{c\ne 0}\}$ into a **linear functional** $\langle v, e_c\rangle$ with bounded norm $\|v\| \le \sqrt{2} H < B = 2H = O(\log T)$.
2. **Nested binary-tree online learning with joint deeper corrections (Section 3):** Because a single predictor $x_{1,i}$ rotated by secret increments $U_{z_{t,i}}$ cannot publicly release $\sum_i \langle v, x_{1,i}\rangle$, the algorithm telescopes $\sum_i \langle v, e_{c_t(i)}\rangle = \sum_{j=1}^D \sum_i \langle v, x_{j-1,i} - x_{j,i}\rangle$ down to a singleton zero predictor $x_{D,i} = 0$. Visiting levels bottom-up ($j = D, \dots, 1$) preserves exact telescoping on pre-correction states; applying every level-$j$ correction $x_{k,i} \leftarrow P(x_{k,i} + \eta \operatorname{sign}(Y) v)$ **jointly to all $k \ge j$** ensures shallower updates are nonexpansive on every deeper pair $(x_{k-1,i}, x_{k,i})$, preserving the potential bound $V_j \le n$ and yielding at most $\lfloor n\varepsilon \rfloor < M$ updates per block.
3. **One-atom supermartingale accounting + deterministic heavy/light split (Sections 4–5):** Conditioned on a common transcript, every level-$j$ predictor depends only on its slot's increments since its last reset, so a single differing jump time marks at most 2 child blocks per level (at most $2MD$ learner charges in fixed universe, $8MD$ in arbitrary universe via slot-permutation invariance and $\le 4$ named jump differences). The self-contained one-atom supermartingale $\mathbb{E}_P[\exp(a\mathcal{L} - b\sum I_s)] \le 1$ rigorously pays for arbitrarily many uncharged `null` responses across all $T \cdot D$ steps using only the worst-case deterministic cap $K$ on non-null charges.

**Minor Erratum Found (Non-Fatal, Section 6 Lower Bound Only):**
In Section 6 (line 178), the self-contained reproof of the known JRSS23 lower bound contains a factor-of-2 arithmetic slip: plugging $\alpha = k\sqrt{m}/8$ into $R \le 16\alpha^2/k^2$ yields $R \le m/4$, **not** $r = m/16$. An explicit deterministic worst-case error vector of $\ell_\infty$-norm $2\alpha$ achieves $R = 3$ (or $4$ under adversarial tie-breaking) $> m/16 = 1$ at $m=16$. Changing $\alpha \le k\sqrt{m}/8$ to $\alpha \le k\sqrt{m}/16$ (lines 178, 185) fixes it immediately with no effect on the $\Omega(T^{1/4}\varepsilon^{-3/4})$ asymptotic lower bound and zero effect on the upper bound.

---

## 2. Line-by-Line Mathematical Audit

### 2.1 Section 1 (Parameters & Boundary Conditions)
Verified for all $T \ge 1$, $0 < \varepsilon \le 1$, $0 < \delta \le 1/2$, $0 < \beta < 1$:
- $D = 1 + \lceil \log_2 T \rceil \ge 1$, $H = \lceil \log_2(2T+1)\rceil = (2T).\text{bit\_length}() \ge 2$, $N = 2^H \ge 2T+1$, $B = 2H \ge 4$.
- Since $\varepsilon \le 1 \le T$, $\sqrt{T\varepsilon} \le T$, so $1 \le w = \lceil \sqrt{T\varepsilon}\rceil \le T$ and $n = \lfloor T/w\rfloor \ge 1$ unconditionally.
- $a = 2\log(1/\delta)/\varepsilon \ge 2\log 2 \approx 1.3863 \ge 1$.
- $\lambda = \min\{1/(16a), \sqrt{\varepsilon/(128aK)}\}$ satisfies $a\lambda \le 1/16$, $\lambda \le 1/16$, $b = 64a^2\lambda^2 \le 1/4$, and $bK \le a\varepsilon/2$.
- **Exact rate verification:**
  - $1/\lambda = \max\{32s/\varepsilon, 16\sqrt{sK}/\varepsilon\}$ where $s = \log(1/\delta)$, since $128aK/\varepsilon = 256sK/\varepsilon^2$.
  - **Fixed universe:** $K = 2MD = 2D(\lceil n\varepsilon\rceil + 1) = O(D(n\varepsilon+1))$, giving
    $$D(A + 2h) = O\!\left(D B L \left(\frac{s}{\varepsilon} + \sqrt{s D}\left(\sqrt{\frac{n}{\varepsilon}} + \frac{1}{\varepsilon}\right)\right)\right) = \widetilde{O}\!\left(\sqrt{\frac{n}{\varepsilon}} + \frac{1}{\varepsilon}\right).$$
  - **Arbitrary universe:** $n\varepsilon \le \sqrt{T\varepsilon}$ and $w < \sqrt{T\varepsilon} + 1$, so $K = D(8M + 2(w+1)) \le D(10\sqrt{T\varepsilon} + 20)$. Also $\sqrt{n/\varepsilon} \le T^{1/4}\varepsilon^{-3/4}$. When $T\varepsilon \ge 1$, $1/\varepsilon \le T^{1/4}\varepsilon^{-3/4}$, so $D(A+2h+h_0) = \widetilde{O}(T^{1/4}\varepsilon^{-3/4})$. Specifically, the polylog factor is $O((\log T)^{5/2} \log(T/\beta)\sqrt{\log(1/\delta)} + (\log T)^2 \log(T/\beta)\log(1/\delta) (T\varepsilon)^{-1/4})$. When $T\varepsilon < 1$, clipping to $[0, T]$ gives worst-case error $\le T = \min\{T, T^{1/4}\varepsilon^{-3/4}\}$.

### 2.2 Section 2 (Shift-Equivariant Cyclic Hilbert Embedding)
- **No wrap-around aliasing:** Since $N = 2^H \ge 2T+1$, $[-T, T]$ injects into $\mathbb{Z}_N$ with $[1, T]$ disjoint from $\{0\}$ and $[-T, -1] \bmod N = [N-T, N-1]$. Thus $\mathbf{1}_{c\bmod N \in [1,T]} = \mathbf{1}_{c>0}$ and $\mathbf{1}_{c\bmod N \in [1,N-1]} = \mathbf{1}_{c\ne 0}$ for all $c \in [-T, T]$.
- **Unit norm & isometry:** For each scale $r = 2^k$ ($0 \le k < H$), exactly $r$ cyclic intervals $I_{r,s}$ contain $c \bmod N$, so $\|e_c\|^2 = \sum_{k=0}^{H-1} r/(Hr) = 1$. Shift $(U_z x)(r,s) = x(r, s-z)$ is a coordinate permutation at each scale, hence an exact isometry satisfying $U_z e_c = e_{c+z}$ for all $z \in \mathbb{Z}$.
- **Readout $v$ and norm bound:** For every origin $o \in \mathbb{Z}_N$, the maximal dyadic tree cells contained in $F$ partition $F$. Any selected cell $I_{r,s}$ has a parent cell of length $2r$ intersecting both $F$ and $F^c$. Because $F$ is a single cyclic interval with $0 \notin F$ (only 2 cyclic boundary transitions), at most 2 disjoint parent cells of length $2r$ can straddle the boundary, and each has at most 1 child in $F$ (even at the top scale $r = N/2$, where the single root cell $\mathbb{Z}_N$ has at most 1 child in $F$ because $0 \notin F$). Thus $\sum_{r,s} p_{r,s} \le 2H$. Since $p_{r,s} \le 1/r$, $\|v\|^2 = H \sum_{r,s} r p_{r,s}^2 \le H \sum_{r,s} p_{r,s} \le 2H^2 < (2H)^2 = B^2$. Also $r p_{r,s} = \frac{1}{2}(\mathbf{1}_{I_{2r,s}\not\subseteq F} + \mathbf{1}_{I_{2r,s-r}\not\subseteq F})\mathbf{1}_{I_{r,s}\subseteq F}$ holds at all scales including $r = N/2$ (confirmed independently by direct averaging over all $N$ origins in `/tmp/attack_hg05.py`).
- **Projection $P$:** Radial projection onto the closed unit ball in a real Hilbert space is 1-Lipschitz (nonexpansive).

### 2.3 Section 3 (Fixed-Universe Learner: Causality, Telescoping & Potential)
- **Causality & Telescoping:** Visiting levels in reverse order $j = D, D-1, \dots, 1$ ensures that when level $j$ is tested, only levels $k > j$ have been updated at step $t$. Hence $(x_{j-1,i}, x_{j,i})$ are both at their post-Step-1, pre-correction states $x^{(0)}$, and $\sum_{j=1}^D d_j = \sum_{i=1}^n \langle v, x_{0,i}^{(0)} - x_{D,i}^{(0)}\rangle = \sum_{i=1}^n \langle v, e_{c_t(i)}\rangle = D_t$ identically.
- **Potential analysis:** For any level-$j$ block ($1 \le j \le D$), track $V_j = \sum_{i=1}^n \|x_{j-1,i} - x_{j,i}\|^2 \ge 0$:
  1. At block start, $x_{j,i} = 0$ and $\|x_{j-1,i}\| \le 1$, so $V_j \le n$.
  2. Dyadic alignment guarantees level $j-1$ never resets strictly inside a level-$j$ block (and level 0 never resets).
  3. Step 1 applies the same isometry $U_{z_{t,i}}$ to both $x_{j-1,i}$ and $x_{j,i}$: $V_j$ is preserved.
  4. Deeper corrections ($k > j$) do not touch levels $j-1$ or $j$: $V_j$ is preserved.
  5. Shallower corrections ($k < j$) apply the same map $x \mapsto P(x + \eta \sigma_k v)$ to both $x_{j-1,i}$ and $x_{j,i}$: nonexpansiveness implies $V_j$ does not increase.
  6. A level-$j$ non-null under the good-noise event ($|Y - d_j| \le h$ and $|Y| \ge A+h$) has $\sigma d_j = |d_j| \ge A$. Since $\|x_{j-1,i}\| \le 1$, $P(x_{j-1,i}) = x_{j-1,i}$, so
     $$V_j^{\text{new}} \le V_j - 2\eta|d_j| + n\eta^2\|v\|^2 \le V_j - \frac{A^2}{nB^2} = V_j - \frac{1}{\varepsilon}.$$
  Consequently, at most $\lfloor n\varepsilon\rfloor \le M - 1$ non-nulls can occur in any block on the good-noise event, so the cap $M$ never triggers.
- **Why this defeats JRSS23 / Paper-8 streams without contradicting lower bounds:** On a fixed universe of size $n$, the JRSS23 Hadamard lower bound requires $T = \Omega(n^2\varepsilon)$ steps to ask $m = n\varepsilon$ orthogonal queries, yielding $\Omega(\sqrt{n/\varepsilon})$ error — matching Section 3's $\widetilde{O}(\sqrt{n/\varepsilon})$ bound! The Henzinger–Sricharan–Steiner (RANDOM 2024) barrier applies only to *output-determined* algorithms; here the learner rotates its internal Hilbert vectors on every signed update $(u, \pm 1)$, including transitions $1 \leftrightarrow 2$ that leave presence unchanged.

### 2.4 Section 4 (Arbitrary-Universe Deterministic Split & Sensitivity)
- **Exactness:** Every item with $m_t(u) < w$ is counted in $Q_t$; upon its $w$-th occurrence it receives an unused slot (at most $\lfloor T/w\rfloor = n$ items can reach $w$ occurrences) with initial jump $z = c_t(u)$ and ordinary $\pm 1$ updates thereafter, while leaving $Q_t$. Unused slots start at count $0$ ($e_0$, readout $0$), receive all public predictor corrections before assignment, and are never reset on assignment (crucially preserving both potential $V_j$ and slot-permutation symmetry!).
- **Light component sensitivity:** Under one replacement (affecting $\le 2$ names $u_1, u_2$), $\Delta_t = Q_t^{(S)} - Q_t^{(S')} \in [-2, 2]$, so every dyadic difference $(Q_r - Q_{l-1})$ changes by at most $4$. For each changed name, $q_t^{(S)}(u)$ and $q_t^{(S')}(u)$ are both identically $0$ after the $(w+1)$-th occurrence in their union list, so $\Delta_t - \Delta_{t-1} \ne 0$ at most $2(w+1)$ times. Each timestamp belongs to at most $D$ completed dyadic intervals, so at most $2(w+1)D$ light nodes differ. Binary decomposition of $[1, t]$ uses $\le D$ completed dyadic intervals, all causal.
- **Heavy component named-jump & slot-permutation sensitivity:**
  - Case analysis confirms each of the $\le 2$ changed names causes at most 2 differing named-jump timestamps (for an added/removed occurrence among the first $w$ of a name with $\ge w+1$ total occurrences: $\tau_w$ and $\tau_{w+1}$; all other cases cause $\le 1$). Total differing named-jump timestamps $|T_{\text{diff}}| \le 4$.
  - Pairing slots of common assigned names across $S, S'$ and pairing remaining active/unused slots leaves at most 2 differing slot pairs ($|I_{\text{diff}}| \le 2$), with all jump discrepancies occurring exclusively at $T_{\text{diff}}$. Because the learner is completely symmetric across all $n$ slots (including unused slots), permuting slots leaves the transcript distribution identical.
- **Union bound:** At most $TD$ learner draws and $\sum_{j=0}^{D-1}\lfloor T/2^j\rfloor < 2T \le TD$ (and $1 = TD$ for $T=1$) light draws, totaling $\le 2TD$ fresh independent Laplace draws. With $L = \log(2TD/\beta)$, all draws stay within $L$ scales simultaneously with probability $\ge 1 - \beta$.

### 2.5 Section 5 (Privacy Accounting Lemma & Full Transcript Privacy)
Every single step of the accounting lemma (lines 129–152) was re-derived from scratch and verified for general continuous output spaces with a single distinguished null atom $\bot$:
1. **One-atom $L_1$ and second-moment bounds:** Because there is a single null atom $\bot$, $|P_s(\bot) - Q_s(\bot)| = |P_s(\Omega_s\setminus\{\bot\}) - Q_s(\Omega_s\setminus\{\bot\})| \le \int_{\Omega_s\setminus\{\bot\}} |f - g|\,d\mu$, giving $\mathbb{E}_{P_s}|1 - e^{-\ell}| \le 2p(e^\lambda - 1) \le 4p\lambda$ (for $\lambda \le 1/16$). By MVT on $e^t$ between $0$ and $-\ell$, $|\ell| \le e^\lambda |1 - e^{-\ell}|$, hence $\mathbb{E}_{P_s}[\ell^2] \le \lambda e^\lambda \mathbb{E}_{P_s}|1 - e^{-\ell}| \le 8p\lambda^2$ (since $4e^{1/16} \approx 4.26 < 8$).
2. **MGF and supermartingale step:** Using $e^x \le 1 + x + x^2$ for $|x| \le 1$ (valid since $|a\ell| \le a\lambda \le 1/16$ and $|\ell| \le 1/16$) and $\mathbb{E}_{P_s}[e^{-\ell}] = 1$ gives $\mathbb{E}_{P_s}[\ell] \le \mathbb{E}_{P_s}[\ell^2]$ and $\mathbb{E}_{P_s}[e^{a\ell}] \le 1 + (a+a^2)\mathbb{E}_{P_s}[\ell^2] \le 1 + 16a^2\lambda^2 p$ (since $a \ge 1$). With $b = 64a^2\lambda^2 \le 1/4$:
   $$\mathbb{E}_{P_s}[e^{a\ell - bI}] = \mathbb{E}_{P_s}[e^{a\ell}] - (1 - e^{-b})\mathbb{E}_{P_s}[e^{a\ell}\mathbf{1}_{I=1}] \le 1 + 16a^2\lambda^2 p - \frac{b}{2}\cdot\frac{1}{2} p = 1.$$
3. **Composition & DP:** Iterating conditional expectations along the fixed transcript order yields $\mathbb{E}_P[\exp(a\mathcal{L} - b\sum I_s)] \le 1$. Because $\sum I_s \le K$ holds **deterministically on every transcript** (via the unconditional block caps $M$, never conditioning on good noise), $\mathbb{E}_P[e^{a\mathcal{L}}] \le e^{bK}$, and Markov's inequality gives $P(\mathcal{L} > \varepsilon) \le e^{bK - a\varepsilon} \le e^{-a\varepsilon/2} = \delta$. Integrating on $\{\mathcal{L} \le \varepsilon\}$ yields $P(E) \le e^\varepsilon Q(E) + \delta$ (and symmetrically for $Q, P$).
4. **Conditional sensitivity & locality:** Conditioned on any common past transcript, all corrections (2) and block counters are public constants. For $j \ge 2$, both $x_{j-1,i}$ and $x_{j,i}$ are reset to $0$ at the start of the parent level-$(j-1)$ block and thereafter depend *only* on slot increments $z_{t',i}$ (never cumulative counts $c_{t'}(i)$!) inside that parent block. For $j=1$, the parent block is the whole horizon $[1, T]$. Thus an unmarked step has $d_j^{(S)} = d_j^{(S')}$ identically. At any marked step, at most 2 paired slots differ, each with $\|x_{j-1,i}\|, \|x_{j,i}\| \le 1$ (enforced unconditionally by $P$), so $|d_j^{(S)} - d_j^{(S')}| \le 2 \cdot 4\|v\| \le 8B$. Censoring $\operatorname{Lap}(d_j, 8B/\lambda)$ onto $(-A-h, A+h)$ preserves $|\ell| \le \lambda$ pointwise and on the null atom (which has strictly positive mass on both sides). Each $t^* \in T_{\text{diff}}$ marks at most 2 child blocks per level, giving total worst-case charges $\le 2MD$ (fixed universe) or $\le D(8M + 2(w+1))$ (arbitrary universe).
5. **Common adaptive supplier (line 160):** Verified valid! Prefix pairing $\pi_t$ at each step $t$ depends only on the realized prefix up to $t$, marks are predictable (depend only on prefix named-jump differences up through $t$), and the pathwise budget $\sum I_s \le K$ holds on every transcript.

### 2.6 Section 6 (Minor Erratum in Lower-Bound Reproof)
- **Lines 178 & 185:** The text states:
  > *"Before rounding the squared error is at most $4\alpha^2/k^2$, so the Hamming loss $R$ is at most $16\alpha^2/k^2$. If $\alpha \le k\sqrt{m}/8$, this is at most $r = m/16$."*
  **Error:** Plugging $\alpha = k\sqrt{m}/8$ into $16\alpha^2/k^2$ gives $16 \cdot (k^2 m/64)/k^2 = m/4$, **not** $m/16$.
  **Explicit counterexample:** At $m=16, k=1, \alpha = \sqrt{16}/8 = 0.5$, take $u = \frac{1}{2}(W_0 + W_1 + W_2 - W_3) \in \{-1, +1\}^{16}$ and deterministic error $\delta_y = 2\alpha u$ (so $\|\delta_y\|_\infty = 2\alpha = 1$). On $b = e_3$, the decoded vector is $\hat{b} = (0.5, 0.5, 0.5, 0.5, 0, \dots, 0)$, which satisfies $\|\hat{b}-b\|_2^2 = 1 = 4\alpha^2/k^2$ yet incurs Hamming loss $R = 3$ (under `>= 0.5` rounding; $R = 4$ under adversarial tie-breaking) $> m/16 = 1$.
  **Fix:** Replace $\alpha \le k\sqrt{m}/8$ by $\alpha \le k\sqrt{m}/16$ (and $k\sqrt{m}/8$ by $k\sqrt{m}/16$ on line 185). Everything else in Section 6 (group privacy $\delta_k \le ke^{k\varepsilon}\delta \le e/100$, the averaging inequality $(m-r)\Pr(R\le r) \le e(r+1) + me/100 < \frac{2}{3}(m-r)$ for $m \ge 16$, and the $T\varepsilon < 1280$ case) is completely correct.

---

## 3. Audit of `verify.py` and Independent Adversarial Attacks

I ran `verify.py` (passes cleanly with exit code 0) and inspected it for blind spots:
- **Blind spot 1 (`lower_test`, lines 411 & 419):** `verify.py` tested random $\pm \alpha$ noise rather than the worst-case algebraic bound `16 * alpha**2 / k**2 <= m / 16`, which masked the factor-of-2 constant typo in Section 6.
- **Blind spot 2 (`utility_test`, lines 294–316):** At tiny horizons $T \le 17$, the calibrated noise margin $h$ exceeds $T$, so the sampled calibrated learner stays silent (honestly noted in Section 7, line 193).
- **Blind spot 3 (`accounting_test`, lines 369–381):** Checks binned censored Laplace rather than the exact continuous integral or end-to-end multi-step supermartingale.

To close every one of these gaps, I implemented an independent pure-Python attack suite in `/tmp/attack_hg05.py` and `/tmp/attack_adaptive.py` (computing $p_{r,s}$ directly by averaging over all $N$ origins, implementing the learner/split from scratch, and attacking both utility and privacy):

| Attack | Setup | Result |
|---|---|---|
| **1a. Paper-8 random-subset-toggle (real distinct items)** | $n=1000$ distinct items, $T=16$, exact calibrated $A=379.5, \eta, M$ (noiseless) | **PASS** — `updates={1: 10}`, potential drop $\ge 1/\varepsilon$ & contraction verified, `max_err = 483.0 <= D*A = 1897.4` |
| **1b. Multi-level Hadamard learning** | $T=64$, 16 Hadamard groups $\times 1000$ ($n=16000$), exact calibrated $A=2023.9$ | **PASS** — `fired={1: 38, 2: 5, 3: 2}` across 3 tree depths, all potential & contraction checks passed, `max_err = 4205.8 <= D*A = 14167.0` |
| **1c. Fully-noisy CALIBRATED DP Hadamard run** | $T=16$, $n=8\times 10^{14}$ (8 exact Hadamard groups), real calibrated Laplace noise with $A+h = 2.85\times 10^{12} \ll n$ | **PASS** — `fired={1: 16}`, `max_noise/h = 0.577`, `max_err / (D(A+2h)) = 0.028` |
| **2. Adversarial split, sensitivity, locality & charge** | 500 random replacement trials ($T \le 24$, up to 6 names, negative counts, up to 5 slots reordered) + 30 aggressive-$\eta$ forced replays | **PASS** — `max_changed_times = 4/4`, `max_changed_slots = 2/2`, `max_light_diff = 4/4`, `max_center_diff/(8B) = 0.043`, `max_charge/K = 0.170`, 0 locality violations |
| **3. End-to-end privacy supermartingale (fixed neighbor)** | 3000 MC transcripts on 3-item replacement neighbor ($T=6$, low threshold forcing 10,261 cap hits) | **PASS** — $\mathbb{E}_P[e^{a\mathcal{L}-bI}] = 0.8397 \pm 0.0003 \le 1$, $\max \mathcal{L} = 0.0018 \ll \varepsilon=1$, empirical hockey-stick $\delta = 0$ |
| **4. Section 6 lower-bound deterministic counterexample** | $m=16, k=1, \alpha=k\sqrt{m}/8=0.5$, $\delta_y = 2\alpha \cdot \frac{1}{2}(W_0+W_1+W_2-W_3)$ | **CONFIRMED TYPO** — $\|\delta_y\|_\infty = 2\alpha$, $\|\hat{b}-b\|_2^2 = 1 = 4\alpha^2/k^2$, $R = 3$ (or $4$) $> m/16 = 1$ |
| **5. Exact closed-form continuous censored Laplace MGF** | 1440 exact analytical integrals across $a \in [1.386, 5000]$, $\lambda \le 1/(16a)$, $T_0 \in [10^{-4}, 30]$, $\mu_1$ near/far from $T_0$ | **PASS** — $\max \mathbb{E}_{P_s}[e^{a\ell - bI}] = 1.000000000000 \le 1.0$ |
| **6. Adaptive-adversary privacy supermartingale (line 160)** | 2000 MC transcripts with adaptive stopping-time injection of single neighbor difference | **PASS** — $\mathbb{E}_P[e^{a\mathcal{L}-bI}] = 0.7306 \le 1.0$, `max_I = 26/128`, 0 locality violations |

---

## 4. Final Recommendation

**`BREAKTHROUGH CONFIRMED (ACCEPT)`**

The upper bound is completely rigorous and settles the polynomial event-level approximate-DP additive exponent for continual turnstile count-distinct at **1/4** (and $\widetilde{O}(\sqrt{n/\varepsilon} + 1/\varepsilon)$ on a fixed universe of size $n$). Before camera-ready publication, the author should make one two-character correction in Section 6 (changing $k\sqrt{m}/8$ to $k\sqrt{m}/16$ on lines 178 and 185, and updating `verify.py` line 402/419 to assert `16 * alpha**2 / k**2 <= m / 16`).
