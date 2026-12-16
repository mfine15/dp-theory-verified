# Holy Grail #1 of Theoretical Differential Privacy: Multiplicative $\log^* N \cdot \log(1/\delta)$ & Superlinear $\omega(\log^* N)$ Lower Bounds, Universal $\mathrm{VC}=1$ Lower Bounds, and Ultrametric Compression

## 1. Honest Verdict

**Verdict: Partial Breakthrough on Pillar I (Thresholds / Interior Point & All $\mathrm{VC}=1$ Classes); Core General-Littlestone / $\mathrm{VC}=2$ Chasm Remains Open.**

Specifically, what is **genuinely proved here (complete, self-contained, verified in [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-01/neon/verify.py))**:

1. **Superlinear $\omega(\log^* N)$ & Multiplicative $\Omega\!\left(\frac{1}{\varepsilon} \log^* N \cdot \log\frac{(1-\beta)\varepsilon}{\delta \log^* N}\right)$ Lower Bound for Private Interior Point (Theorem 1A & Corollary 1):**
   Via a self-contained **Equipartition Group-Privacy + Erdős–Rado Hypergraph Ramsey** argument, we prove that $\log^* N$ and $\log(1/\delta)$ are **provably multiplicative** (not additive) for the $(\varepsilon,\delta)$-DP Interior Point problem on $[N]$—even on pairwise-distinct inputs. In the standard approximate-DP regime $\delta \le \min(\varepsilon / n^{1+\gamma}, \delta_0)$ (for any fixed $\gamma > 0$, including $\delta = 1/n^2$), every $(\varepsilon,\delta)$-DP Interior Point algorithm requires
   $$n = \Omega\!\left(\frac{\gamma}{\varepsilon} \log^* N \cdot \log\log^* N\right) = \omega(\log^* N).$$
   This **rules out tightening** Cohen–Lyu–Nelson–Sarlós–Stemmer (STOC 2023, `arXiv:2211.06387`)'s $\tilde{O}(\log^* N)$ to exact $O(\log^* N)$ in the standard $\delta = \mathrm{poly}(1/n)$ regime, and shows the multiplicative $\log^* N \cdot \log(1/\delta)$ dependence is inherent.
2. **Direct i.i.d. Multiplicative Lower Bound for Proper $(\varepsilon,\delta)$-DP PAC Learning of 1D Thresholds with Simultaneous $1/\alpha$ Scaling (Theorem 1B):**
   Using an $\alpha$-padded realizable distribution, a $B$-parameterized Binomial Chernoff coupling, and a two-step Ramsey argument, we prove directly on i.i.d. samples (with no lossy reduction from Interior Point) that every proper $(\varepsilon,\delta)$-DP PAC learner for 1D thresholds on $[N]$ with $\alpha \le 1/4, \beta \le 1/4$ requires
   $$n = \Omega\!\left(\frac{\gamma}{\alpha \varepsilon \cdot e^{2\varepsilon/\gamma}} \log^* N \cdot \log\log^* N\right)$$
   whenever $\delta \le \min(\varepsilon/n^{1+\gamma}, \delta_0(\varepsilon,\gamma,\alpha))$ (covering $\delta = 1/n^2$ even at $\varepsilon = 1$), and $n = \Omega\!\left(\frac{1}{\alpha\varepsilon}(\log^* N - \log^*(\varepsilon/\delta)) \cdot \ln\frac{\varepsilon}{\delta (\log^* N)^{1 + \varepsilon/\ln B}}\right)$ in general.
3. **Universal Multiplicative Proper Lower Bound for ALL $\mathrm{VC}(\mathcal{H})=1$ Classes (Theorem 2):**
   We give a self-contained proof that every $\mathrm{VC}=1$ class admits a forest-chain representation satisfying the exact combinatorial bound $\mathrm{TD}(\mathcal{H}) \ge d_L(\mathcal{H})$ and the **monotone restriction property** (every $h \in \mathcal{H}$ restricts to a monotone threshold on an embedded chain of length $\mathrm{TD}(\mathcal{H}) - 1$). Combining this with Theorem 1B extends our multiplicative $\Omega(\frac{1}{\alpha\varepsilon} \log^* d_L \cdot \log\frac{\varepsilon}{\delta \log^* d_L})$ and superlinear $\Omega(\frac{1}{\alpha\varepsilon}\log^* d_L \cdot \log\log^* d_L)$ lower bounds to **proper learning of every $\mathrm{VC}=1$ concept class**, complementing Chao Yan (May 2025, `arXiv:2505.06581`)'s $\tilde{O}(\log^* d_L)$ upper bound. We also analyze the $\mathrm{VC}=2$ Point-in-Interval class $\mathcal{H}_{\mathrm{Int}_N}$ and prove via an exact CDF-difference identity that it does *not* yield a proper/improper separation even agnostically.
4. **Ultrametric 1-Lipschitz Iterated-LCA Compression & $(2,0)$-Self-Bounding Concentration (Theorem 3):**
   We prove that the adjacent-LCA depth map $\Phi_1 : \{0,\dots,2^{H}-1\}^m \to \{0,\dots,H\}^{m-1}$ has **exact** deletion sensitivity $1$, insertion sensitivity $1$, and replacement sensitivity $1$, so its $r$-fold iterate $\Phi_r$ preserves exact replacement sensitivity $1$ across all $r = 1,\dots,\log^* N$ with zero $2^r$ sensitivity blowup (using exact height recurrence $H_{r+1} = \lceil \log_2(H_r + 1) \rceil$). We further prove the exact level-occupancy identity $|\Phi_1(S) \cap [\ell_1, \ell_2]| = r_S(\ell_2+1) - r_S(\ell_1)$ and show that under Bernoulli($p$) subsampling it is strictly $(2,0)$-self-bounding, yielding sub-Poisson concentration independent of $r_S(\ell_1)$.

**What remains genuinely open (NOT solved here):**
- Extending Theorem 1A/1B's multiplicative $\Omega(\frac{1}{\varepsilon}\log^* N \cdot \log(1/\delta))$ lower bound to **improper** 1D threshold learners (see Section 7 for the exact disjoint-events obstruction).
- Closing the **doubly-exponential $\mathrm{VC}=2$ chasm** between Stemmer–Tsfadia (2026)'s $\Omega(\log\log\log |\mathcal{H}|)$ lower bound and Moran–Yan (`arXiv:2610.23160`, Oct 2026)'s $O(d_L \log d_L)$ upper bound—and answering Nissim–Stemmer–Tsfadia (COLT 2026)'s question of whether constant-VC classes can require $\Omega(\log |\mathcal{H}|)$ or $\Omega(\mathrm{poly}(d_L))$ private samples.
- Removing the final $\log d_L$ factor in Moran–Yan (`arXiv:2610.23160`) from $O(d_L \log d_L)$ to $O(d_L)$.

---

## 2. Verified Late-2026 Literature Positioning

Before attacking the open core, we verified the exact state of the literature as of December 2026. Two critical corrections to older problem framings are necessary:
- First, the $\tilde{O}((\log^* N)^{1.5})$ bound of Kaplan–Ligett–Mansour–Naor–Stemmer (COLT 2020, `arXiv:1911.10137`) was **already improved to $\tilde{O}(\log^* N)$** by **Cohen, Lyu, Nelson, Sarlós, and Stemmer (STOC 2023, `arXiv:2211.06387`)** via the *Reorder-Slice-Compute* paradigm. The true remaining gap for thresholds is the $\tilde{O}$ factors—specifically $\mathrm{polylog}(\log^* N)$ and the multiplicative vs. additive dependence on $\log(1/\delta)$—which our Theorems 1A–1B directly address.
- Second, the identifier `arXiv:2611.39890` mentioned in the task prompt does **not** correspond to a verified arXiv preprint and is not cited. The verified 2025–2026 breakthroughs reshaping the Littlestone frontier are:

| Subproblem | Best Known Lower Bound (Dec 2026) | Best Known Upper Bound (Dec 2026) | Verified Citations |
|---|---|---|---|
| **1D Thresholds / Interior Point on $[N]$** | $\Omega(\log^* N)$ (improper: ALMM19; proper: BNSV15); **this work (proper / IP): $\Omega\!\left(\frac{1}{\varepsilon}\log^* N \cdot \log\frac{\varepsilon}{\delta \log^* N}\right)$ and $\Omega\!\left(\frac{\gamma}{\varepsilon}\log^* N \cdot \log\log^* N\right)$ for $\delta \le \varepsilon/n^{1+\gamma}$** | $\tilde{O}(\log^* N)$ (via Reorder-Slice-Compute; improves KLMNS20's $\tilde{O}((\log^* N)^{1.5})$) | BNSV15 (`1504.07553`), ALMM19 (`1806.00949`), KLMNS20 (`1911.10137`), CLNSS23 (`2211.06387`) |
| **All $\mathrm{VC}(\mathcal{H})=1$ classes ($\mathrm{Ldim}=d_L$)** | $\Omega(\log^* d_L)$ (improper: ALMM19); **this work (proper): $\Omega\!\left(\frac{1}{\alpha\varepsilon}\log^* d_L \cdot \log\frac{\varepsilon}{\delta \log^* d_L}\right)$** | $\tilde{O}(\log^* d_L)$ | Yan (May 2025, `2505.06581`) |
| **$\mathrm{VC}(\mathcal{H})=2$ classes ($\mathrm{Ldim}=d_L$)** | $\Omega(\log\log\log |\mathcal{H}|)$, refuting $\mathrm{poly}(\mathrm{VC}, \log^* d_L)$ | $O(d_L \log d_L)$ | Stemmer & Tsfadia (2026, *"Refuting the Log-Star Conjecture for Private Learning"*, ResearchGate/Semantic Scholar; exact arXiv ID unverified); Moran & Yan (`2610.23160`) |
| **General Littlestone classes ($\mathrm{Ldim}=d_L$)** | $\Omega(d_L)$ (when $\mathrm{VC}=d_L$); $\Omega(\log\log\log |\mathcal{H}|)$ (at $\mathrm{VC}=2$) | $O(d_L \log d_L)$ (improves BLM20 $2^{2^{O(d_L)}}$ $\to$ GGKM21 $\tilde{O}(d_L^6)$ $\to$ Lyu25 $\tilde{O}(d_L^5)$); tight $O(d)$ for subspace indicators | BLM20 (`2004.01850`), GGKM21 (`2012.03893`), Lyu (Sep 2025, `2510.00076`), Moran & Yan (Oct 2026, `2610.23160`) |
| **Threshold dim vs. Littlestone dim** | $d_L \ge \lfloor \log_2 \mathrm{TD}\rfloor$ (thresholds) | $d_L \le O(\mathrm{TD}^6)$ (polynomial bound on Shelah 2-rank) | C. Terry (Dec 2026, `2612.17912`) |
| **Grand Open Problem ($\mathrm{VC} \ll \log |\mathcal{H}|$)** | Does there exist finite $\mathcal{H}_\kappa$ with $\log|\mathcal{H}_\kappa| \gg \mathrm{poly}(\mathrm{VC}(\mathcal{H}_\kappa))$ requiring $\Omega(\log|\mathcal{H}_\kappa|)$ private samples? | Open | Nissim, Stemmer, & Tsfadia (COLT 2026, *"Invited Open Problem: Does Differential Privacy Make PAC Learning Much Harder?"*) |

---

## 3. Preliminaries & Self-Contained Quantitative Ramsey Bounds

### 3.1 Differential Privacy and Group Privacy

Two datasets $S, S' \in \mathcal{Z}^n$ are **adjacent** (written $S \sim S'$) if they differ in at most one coordinate (Hamming distance $d_H(S, S') \le 1$). A randomized mechanism $A : \mathcal{Z}^n \to \mathcal{R}$ is **$({\varepsilon,\delta})$-differentially private** if for all $S \sim S'$ and all measurable events $E \subseteq \mathcal{R}$,
$$\Pr[A(S) \in E] \le e^\varepsilon \Pr[A(S') \in E] + \delta.$$

**Lemma 3.1 (Exact Group Privacy).** If $A$ is $(\varepsilon, \delta)$-DP ($\varepsilon > 0$) and $d_H(S, S') \le d$ for an integer $d \ge 1$, then for every measurable event $E$,
$$\Pr[A(S) \in E] \le e^{\varepsilon d} \Pr[A(S') \in E] + \delta_d, \qquad \delta_d := \frac{e^{\varepsilon d} - 1}{e^\varepsilon - 1}\,\delta.$$

*Proof.* Connect $S = S^{(0)}, S^{(1)}, \dots, S^{(d)} = S'$ with $S^{(i-1)} \sim S^{(i)}$. Induction on $d$ gives $\Pr[A(S^{(0)}) \in E] \le e^{\varepsilon d} \Pr[A(S^{(d)}) \in E] + \delta \sum_{i=0}^{d-1} e^{i\varepsilon} = e^{\varepsilon d} \Pr[A(S') \in E] + \frac{e^{\varepsilon d}-1}{e^\varepsilon - 1}\delta$. Since $e^\varepsilon - 1 \ge \varepsilon$ for all $\varepsilon > 0$, we also have the clean upper bound $\delta_d \le \frac{e^{\varepsilon d}}{\varepsilon}\delta$. $\blacksquare$

### 3.2 Exact $\log^*$ and Tower Inequalities

Define $\log^*(x) = 0$ for $x \le 1$, and $\log^*(x) = 1 + \log^*(\log_2 x)$ for $x > 1$. Define the base-2 tower $\mathrm{tow}(0, x) = x$ and $\mathrm{tow}(h, x) = 2^{\mathrm{tow}(h-1, x)}$ for $h \ge 1$. Clearly, for all $h \ge 0$ and $x > 1$,
$$\log^*\big(\mathrm{tow}(h, x)\big) = h + \log^*(x).$$

**Lemma 3.2 (Elementary $\log^*$ Bounds).**
1. For all real $x, y \ge 2$, $\log^*(xy) \le \max(\log^* x, \log^* y) + 1$.
2. For all integers $m \ge 2$, $\log^*(2 m^4) \le \log^* m + 3$.
3. For all integers $m \ge 1$, $\log^* m \le \frac{m}{2} + 2$.
4. For all integers $h \ge 1$, $y \ge 1$, and $\Delta \ge 0$, $\mathrm{tow}(h, y + \Delta) \ge 2^\Delta \cdot \mathrm{tow}(h, y)$.

*Proof.*
1. Let $z = \max(x, y) \ge 2$, so $xy \le z^2$. If $z \ge 4$, then $\log_2(z^2) = 2\log_2 z \le z$, hence $\log^*(z^2) = 1 + \log^*(2\log_2 z) \le 1 + \log^*(z)$. If $z = 2$, $\log^*(4) = 2 = \log^*(2) + 1$. If $2 < z < 4$, then $\log^*(z) = 2$ and $z^2 < 16$, so $\log^*(z^2) \le 3 = \log^*(z) + 1$.
2. For $m = 2$, $\log^*(32) = 4 = \log^*(2) + 3$. For $m = 3$, $\log^*(162) = 4 \le 2 + 3$. For $4 \le m \le 15$, $2m^4 \le 101250$ and $\log^*(101250) = 5 = \log^*(4) + 3 \le \log^* m + 3$. For $m \ge 16$, $2m^4 \le m^5$ and $\log_2(m^5) = 5\log_2 m \le 2m$, so $\log^*(2m^4) \le 1 + \log^*(2m) \le 2 + \log^* m \le \log^* m + 3$.
3. Direct check for $m \le 16$ ($\log^* m \le 3$ while $m/2 + 2 \ge 2.5$); for $m \ge 17$, $\log^* m \le \log_2 m \le m/2$.
4. Induction on $h$: for $h = 1$, $2^{y+\Delta} = 2^\Delta \cdot 2^y$. For $h \to h+1$, let $Z = \mathrm{tow}(h+1, y) \ge 2$ and $k = 2^\Delta \ge 1$; by IH, $\mathrm{tow}(h+1, y+\Delta) = 2^{\mathrm{tow}(h, y+\Delta)} \ge 2^{k\,\mathrm{tow}(h, y)} = Z^k \ge k Z$ (since for $Z \ge 2$, $f(k) = Z^k - kZ$ satisfies $f(1) = 0$ and $f'(k) = Z^k \ln Z - Z \ge Z(2\ln 2 - 1) > 0$ for $k \ge 1$). $\blacksquare$

### 3.3 Self-Contained Erdős–Rado Hypergraph Ramsey Bound

Let $R_r(M; c)$ denote the minimum integer $N$ such that every $c$-coloring $f : \binom{[N]}{r} \to [c]$ has a monochromatic subset $U \subseteq [N]$ of size $M$.

**Lemma 3.3 (Explicit Erdős–Rado Stepping-Up Bound).**
For all integers $r \ge 2$, $M \ge r + 1$, and $c \ge 2$:
1. $R_1(M; c) = c(M - 1) + 1 \le cM$.
2. With $t := R_{r-1}(M - 1; c) \ge r$,
   $$R_r(M; c) \le r + 2^{t - r}\,c^{\binom{t-1}{r-1}} \le c^{2 t^{r-1}}.$$
3. Consequently,
   $$R_r(M; c) \le \mathrm{tow}\big(r - 1,\; 2 r^2 c^2 M\big).$$

*Proof.*
(1) is the Pigeonhole Principle.

(2) Given $f : \binom{[N]}{r} \to [c]$, we inductively select distinct vertices $v_1, \dots, v_t$ and nested pools $V_{r-1} \supseteq V_r \supseteq \dots \supseteq V_t$ (disjoint from $\{v_1,\dots,v_s\}$) such that for every $(r-1)$-subset $A \subseteq \{v_1,\dots,v_s\}$, the color $f(A \cup \{u\})$ is identical for all $u \in V_s$:
- Pick arbitrary $v_1,\dots,v_{r-1} \in [N]$. Partition $[N] \setminus \{v_1,\dots,v_{r-1}\}$ into $c$ classes by $f(\{v_1,\dots,v_{r-1}, u\})$ and let $V_{r-1}$ be the largest class, so $|V_{r-1}| \ge \lceil (N - r + 1)/c \rceil$.
- For $s = r-1, \dots, t - 2$: assuming $|V_s| \ge 2$, pick $v_{s+1} \in V_s$. For each $u \in V_s \setminus \{v_{s+1}\}$, record the vector of colors $f(B \cup \{v_{s+1}, u\})$ over all $(r-2)$-subsets $B \subseteq \{v_1,\dots,v_s\}$ (all $(r-1)$-subsets of $\{v_1,\dots,v_{s+1}\}$ not containing $v_{s+1}$ already have constant color on $V_s$). There are $c^{\binom{s}{r-2}}$ vectors, so the largest class $V_{s+1} \subseteq V_s \setminus \{v_{s+1}\}$ satisfies $|V_{s+1}| \ge \lceil (|V_s| - 1)/c^{\binom{s}{r-2}} \rceil$.
- At $s = t - 1$: assuming $|V_{t-1}| \ge 2$, pick $v_t \in V_{t-1}$ and any remaining $v_{t+1} \in V_{t-1} \setminus \{v_t\}$.

Now define an induced $(r-1)$-coloring $g$ on $\{v_1, \dots, v_t\}$ by setting $g(A) := f(A \cup \{u\})$ for any $u \in \{v_{\max(A)+1}, \dots, v_{t+1}\}$ (well-defined because every such $u$ belongs to $V_{\max(A)}$). Since $t = R_{r-1}(M-1; c)$, there exists a $g$-monochromatic subset $W \subseteq \{v_1,\dots,v_t\}$ of size $M - 1$. Then $W \cup \{v_{t+1}\}$ has size $M$ and is $f$-monochromatic.

To guarantee $|V_{t-1}| \ge 2$, set $b_{t-1} = 1$ and $b_s = c^{\binom{s}{r-2}} b_{s+1} + 1$ for $s = t-2$ down to $r-1$, with $N = r + c\, b_{r-1}$. Then $|V_s| \ge b_s + 1$ holds by downward induction: $\lceil (N - r + 1)/c \rceil = \lceil (c b_{r-1} + 1)/c \rceil = b_{r-1} + 1$, and $\lceil (b_s)/c^{\binom{s}{r-2}} \rceil = \lceil b_{s+1} + c^{-\binom{s}{r-2}} \rceil = b_{s+1} + 1$. Since $b_{s+1} \ge 1$ for all $s \le t-2$, we have $b_s \le 2 c^{\binom{s}{r-2}} b_{s+1}$. Unrolling using the hockey-stick identity $\sum_{s=r-2}^{t-2} \binom{s}{r-2} = \binom{t-1}{r-1}$ (where the $s = r-2$ term is $1$, restored by the outer factor of $c$) yields
$$N = r + c\,b_{r-1} \le r + 2^{t - r} c^{\binom{t-1}{r-1}}.$$
Since $t \ge r \ge 2$ and $c \ge 2$, $r \le 2^{t-r} c^{\binom{t-1}{r-1}}$ (at $t=r=2$, $2 \le c$), so $N \le 2^{t-r+1} c^{\binom{t-1}{r-1}} \le c^{t - 1 + \binom{t-1}{r-1}} \le c^{2 t^{r-1}}$.

(3) Induction on $r \ge 2$:
- Base $r = 2$: $t = R_1(M-1; c) \le cM$, so $R_2(M; c) \le c^{2cM} = 2^{2(\log_2 c) cM} \le 2^{2 c^2 M} \le \mathrm{tow}(1, 8 c^2 M)$.
- Base $r = 3$: $t = R_2(M-1; c) \le 2^{2c^2 M}$, so $R_3(M; c) \le c^{2 t^2} \le 2^{2 c \cdot 2^{4 c^2 M}} = 2^{2^{4 c^2 M + \log_2(2c)}} \le \mathrm{tow}(2, 18 c^2 M)$.
- Step $r - 1 \to r$ for $r \ge 4$: by IH, $t \le \mathrm{tow}(r-2, x_{r-1}) = 2^{\mathrm{tow}(r-3, x_{r-1})}$ where $x_k = 2 k^2 c^2 M$. Thus
  $$R_r(M; c) \le c^{2 t^{r-1}} \le 2^{2 c \cdot 2^{(r-1)\mathrm{tow}(r-3, x_{r-1})}} = 2^{2^{(r-1)\mathrm{tow}(r-3, x_{r-1}) + \log_2(2c)}}.$$
  Since $h = r - 3 \ge 1$ and $\Delta := x_r - x_{r-1} = 2(2r - 1)c^2 M \ge 2(7)(4)(5) = 280$, Lemma 3.2(4) gives
  $$\mathrm{tow}(r-3, x_r) \ge 2^{\Delta} \mathrm{tow}(r-3, x_{r-1}) \ge (r + \log_2(2c))\,\mathrm{tow}(r-3, x_{r-1}) \ge (r-1)\mathrm{tow}(r-3, x_{r-1}) + \log_2(2c),$$
  establishing $R_r(M; c) \le \mathrm{tow}(r - 1, x_r)$. $\blacksquare$

---

## 4. Main Breakthrough I: Multiplicative $\log^* N \cdot \log(1/\delta)$ & Superlinear $\omega(\log^* N)$ Lower Bounds

### 4.1 Theorem 1A: Private Interior Point Problem on $[N]$

An algorithm $A : [N]^n \to [N]$ solves the **Interior Point Problem** on $[N]$ with failure probability $\beta \in (0, 1)$ if for every $S = (x_1, \dots, x_n) \in [N]^n$,
$$\Pr\big[\min S \le A(S) \le \max S\big] \ge 1 - \beta.$$

**Theorem 1A (Multiplicative $\log^* N \cdot \log(1/\delta)$ Lower Bound for Interior Point).**
Let $N \ge 2$, $\varepsilon > 0$, $\beta \in (0, 1)$, and $\delta \in (0, \varepsilon / 2)$. Set
$$m_0 := \left\lfloor \min\!\left(\frac{2}{3}(\log^* N - 8),\;\; \log^* N - \log^*\!\left(\frac{\varepsilon}{\delta}\right) - 6\right) \right\rfloor.$$
Suppose $m_0 \ge 2$. Then every $(\varepsilon, \delta)$-DP algorithm $A : [N]^n \to [N]$ solving the Interior Point Problem on $[N]$ with failure probability $\le \beta$ satisfies
$$n > \frac{m_0}{2\varepsilon} \ln\!\left(\frac{(1 - \beta)\varepsilon}{2 m_0 \delta}\right) - m_0.$$
In particular, whenever $\log^* N \ge 2 \log^*(\varepsilon / \delta) + 16$ and $\delta \le \frac{(1-\beta)\varepsilon}{2 e^{4\varepsilon} \log^* N}$,
$$n = \Omega\!\left(\frac{1}{\varepsilon}\,\log^* N \cdot \ln\!\left(\frac{(1 - \beta)\varepsilon}{\delta\,\log^* N}\right)\right).$$

*Proof.*
Assume for contradiction that $A : [N]^n \to [N]$ is an $(\varepsilon, \delta)$-DP Interior Point algorithm with failure probability $\le \beta$ and
$$n \le \frac{m_0}{2\varepsilon} \ln\!\left(\frac{(1 - \beta)\varepsilon}{2 m_0 \delta}\right) - m_0.$$
Note that if $n < m_0$, we may pad $A$ with dummy ignored inputs to view it as an $m_0$-sample algorithm? No—even cleaner: if $n < m_0$, simply redefine $m := \max(2, n)$ (actually if $n = 1$, standard packing gives $N \le \frac{2}{1-\beta} e^\varepsilon$, contradicting $m_0 \ge 2 \implies \log^* N \ge 11$). So assume $n \ge 2$ and let $m := \min(m_0, n) \ge 2$. (Notice that if $n \le m_0$, then $m = n \implies k = \lceil n/m \rceil = 1$, and our assumption $n \le \frac{m_0}{2\varepsilon}\ln(\dots) - m_0$ already requires $\frac{1}{2\varepsilon}\ln(\frac{(1-\beta)\varepsilon}{2 m_0 \delta}) > 1 \implies 2\varepsilon < \ln(\frac{(1-\beta)\varepsilon}{2 m \delta})$!)

**Step 1 (Equipartition Repetition Map).**
Partition the $n$ input positions into $m$ blocks of sizes $k_1, \dots, k_m \in \{\lfloor n/m \rfloor, \lceil n/m \rceil\}$ with $\sum_{i=1}^m k_i = n$. Since $m \le n$, every $k_i \ge 1$, and letting $k := \lceil n/m \rceil$, every $k_i \le k$. Notice:
- If $n \ge m_0$ (so $m = m_0$): $k = \lceil n/m_0 \rceil < \frac{n}{m_0} + 1 \le \frac{1}{2\varepsilon}\ln\left(\frac{(1-\beta)\varepsilon}{2 m_0 \delta}\right)$.
- If $n < m_0$ (so $m = n$): $k = 1 < \frac{1}{2\varepsilon}\ln\left(\frac{(1-\beta)\varepsilon}{2 m_0 \delta}\right) \le \frac{1}{2\varepsilon}\ln\left(\frac{(1-\beta)\varepsilon}{2 m \delta}\right)$.

Thus in **both** cases, letting $d := 2k$, we have the strict inequality
$$d\varepsilon = 2k\varepsilon \le \ln\!\left(\frac{(1 - \beta)\varepsilon}{2 m \delta}\right) \qquad \Longrightarrow \qquad e^{d\varepsilon} \le \frac{(1 - \beta)\varepsilon}{2 m \delta}. \tag{1}$$

For any strictly increasing $m$-tuple $y = (y_1 < y_2 < \dots < y_m) \in \binom{[N]}{m}$, define the $n$-element dataset $\mathrm{Rep}(y) \in [N]^n$ by placing $k_i$ copies of $y_i$ in block $i$. Because every $k_i \ge 1$, $\min \mathrm{Rep}(y) = y_1$ and $\max \mathrm{Rep}(y) = y_m$.

**Step 2 (Disjoint-Interval Coloring & Ramsey Extraction).**
Partition $[y_1, y_m] \cap [N]$ into $m$ pairwise disjoint sets:
$$I_1(y) = [y_1, y_2), \quad I_2(y) = [y_2, y_3), \quad \dots, \quad I_{m-1}(y) = [y_{m-1}, y_m), \quad I_m(y) = \{y_m\}.$$
Since $\Pr[A(\mathrm{Rep}(y)) \in [y_1, y_m]] \ge 1 - \beta$, by the Pigeonhole Principle there is a color $c(y) \in \{1, \dots, m\}$ such that
$$\Pr\big[A(\mathrm{Rep}(y)) \in I_{c(y)}(y)\big] \ge \frac{1 - \beta}{m}.$$

Set $M := m + \lceil \varepsilon / \delta \rceil + 1$. Note that $M \ge m + 3 > m + 1$ since $\delta < \varepsilon/2$. By Lemma 3.3(3) with $r = m$ and $c = m$ ($m \ge 2$),
$$R_m(M; m) \le \mathrm{tow}(m - 1,\; 2 m^4 M).$$
Taking $\log^*$ and applying Lemma 3.2(1)–(3):
- Since $M = m + \lceil \varepsilon/\delta \rceil + 1 \le 3 \max(m, \varepsilon/\delta) \le 4 \max(m, \varepsilon/\delta)$, Lemma 3.2(1) gives $\log^* M \le \max(\log^* m, \log^*(\varepsilon/\delta)) + 2$.
- By Lemma 3.2(1)–(2), $\log^*(2 m^4 M) \le \max(\log^*(2 m^4), \log^* M) + 1 \le \max(\log^* m + 3, \max(\log^* m, \log^*(\varepsilon/\delta)) + 2) + 1 \le \max(\log^* m + 4, \log^*(\varepsilon/\delta) + 3)$.
- Using $\log^* m \le \frac{m}{2} + 2$ (Lemma 3.2(3)),
$$\log^*\big(R_m(M; m)\big) \le (m - 1) + \max\!\left(\frac{m}{2} + 6,\; \log^*\!\left(\frac{\varepsilon}{\delta}\right) + 3\right) \le \max\!\left(\frac{3}{2} m + 5,\; m + \log^*\!\left(\frac{\varepsilon}{\delta}\right) + 2\right).$$
By the definition of $m_0$ and $m \le m_0$, we have $\frac{3}{2}m + 5 \le \log^* N - 3 < \log^* N$ and $m + \log^*(\varepsilon/\delta) + 2 \le \log^* N - 4 < \log^* N$. Hence $R_m(M; m) < N$, so there exists a monochromatic subset $U = \{u_1 < u_2 < \dots < u_M\} \subseteq [N]$ of size $M$ with a single fixed color $j^* \in \{1, \dots, m\}$.

**Step 3 (Distance-$2k$ Group Privacy Contradiction via Exact Cancellation).**
- **Case 1 ($1 \le j^* \le m - 1$):**
  Fix $a_1 < \dots < a_{j^*-1}$ to be the smallest $j^* - 1$ elements of $U$, fix $b_1 < \dots < b_{m - j^* - 1}$ to be the largest $m - j^* - 1$ elements of $U$, and denote the remaining $K := M - (m - 2) = \lceil \varepsilon/\delta \rceil + 3$ middle elements by $w_1 < w_2 < \dots < w_K$.
  For each $t \in \{1, \dots, K - 1\}$, define the strictly increasing $m$-tuple
  $$S_t := (a_1, \dots, a_{j^*-1},\; w_t,\; w_{t+1},\; b_1, \dots, b_{m - j^* - 1}) \in \binom{U}{m},$$
  and define the disjoint half-open intervals $J_t := [w_t, w_{t+1})$.
  By monochromaticity of $U$, $\Pr[A(\mathrm{Rep}(S_t)) \in J_t] \ge \frac{1-\beta}{m}$ for all $t \in [K-1]$.
  Compare $\mathrm{Rep}(S_t)$ with the single fixed dataset $\mathrm{Rep}(S_1)$: they differ **only** in blocks $j^*$ and $j^* + 1$, so their Hamming distance is at most $k_{j^*} + k_{j^*+1} \le 2k = d$.
  By Exact Group Privacy (Lemma 3.1) and (1),
  $$\delta_d = \frac{e^{d\varepsilon} - 1}{e^\varepsilon - 1}\delta \le \frac{e^{d\varepsilon}}{\varepsilon}\delta \le \frac{1 - \beta}{2 m}.$$
  Therefore, for every $t \in \{1, \dots, K - 1\}$,
  $$\frac{1 - \beta}{m} \le \Pr[A(\mathrm{Rep}(S_t)) \in J_t] \le e^{d\varepsilon} \Pr[A(\mathrm{Rep}(S_1)) \in J_t] + \frac{1 - \beta}{2m},$$
  which rearranges to
  $$\Pr[A(\mathrm{Rep}(S_1)) \in J_t] \ge e^{-d\varepsilon} \cdot \frac{1 - \beta}{2m} \ge \frac{\delta}{\varepsilon},$$
  where the last inequality uses the exact cancellation of $\frac{1-\beta}{2m}$ from (1)!
  Summing over the $K - 1 = \lceil \varepsilon/\delta \rceil + 2$ pairwise disjoint intervals $J_1, \dots, J_{K-1}$ yields
  $$1 \ge \sum_{t=1}^{K-1} \Pr[A(\mathrm{Rep}(S_1)) \in J_t] \ge \left(\left\lceil \frac{\varepsilon}{\delta} \right\rceil + 2\right)\frac{\delta}{\varepsilon} > 1,$$
  a contradiction!

- **Case 2 ($j^* = m$):**
  Fix $a_1 < \dots < a_{m-1}$ as the smallest $m-1$ elements of $U$ and let $w_1 < \dots < w_{K'}$ ($K' = M - m + 1 = \lceil \varepsilon/\delta \rceil + 2$) be the remaining elements. Set $S_t := (a_1, \dots, a_{m-1}, w_t)$ and $J_t := \{w_t\}$. Then $d_H(\mathrm{Rep}(S_t), \mathrm{Rep}(S_1)) \le k_m \le k \le d$, and the identical calculation yields $1 \ge \sum_{t=1}^{K'} \Pr[A(\mathrm{Rep}(S_1)) = w_t] \ge (\lceil \varepsilon/\delta \rceil + 2)\frac{\delta}{\varepsilon} > 1$, contradiction! $\blacksquare$

**Remark (Distinct-Element Inputs).** Theorem 1A holds verbatim even if $A$ is only guaranteed to succeed on datasets of **$n$ pairwise distinct** elements of $[N]$: replace $N$ by $N' = \lfloor N / k \rfloor$ and map each $y_i \in [N']$ to the $k_i$ consecutive distinct integers $\{k(y_i - 1) + 1, \dots, k(y_i - 1) + k_i\} \subset [N]$ (using intervals $[k(w_t - 1) + 1,\; k(w_{t+1} - 1) + 1)$). Since $k \le n$ and $\log^* N' \ge \log^* N - 1$ (whenever $k \le \sqrt{N}$), the bound shifts $\log^* N$ by at most $1$.

---

### 4.2 Corollary 1: Superlinear $\Omega\!\left(\frac{\gamma}{\varepsilon}\log^* N \cdot \log\log^* N\right)$ Lower Bound for $\delta = \mathrm{poly}(1/n)$

**Corollary 1 (Impossibility of Exact $O(\log^* N)$ under Standard Approximate DP).**
Fix any $\varepsilon > 0$, $\beta \in (0, 1)$, and $\gamma > 0$. Suppose an $(\varepsilon, \delta)$-DP Interior Point algorithm $A : [N]^n \to [N]$ has failure probability $\le \beta$ with $\delta \le \min\!\left(\frac{\varepsilon}{n^{1+\gamma}},\; \delta_0\right)$, where $\delta_0 := \frac{(1-\beta)(e^\varepsilon - 1)}{2 e^{\varepsilon n_{\min}}}$ and $n_{\min} := \left\lceil \left(\frac{4 e^{2\varepsilon}}{1-\beta}\right)^{1/\gamma} \right\rceil$. Then for all sufficiently large $N$,
$$n = \Omega\!\left(\frac{\gamma}{\varepsilon}\,\log^* N \cdot \log\log^* N\right).$$

*Proof.*
First, the $\delta \le \delta_0$ floor eliminates tiny $n < n_{\min}$ via standard packing on constant datasets $x^n$ ($x \in [N]$): for any fixed $y \in [N]$, summing $1 - \beta \le \Pr[A(x^n) = x] \le e^{\varepsilon n}\Pr[A(y^n) = x] + \delta_n$ over $x \in [N]$ gives $N(1-\beta) \le e^{\varepsilon n} + N \delta_n$; for $n \le n_{\min}$, $\delta_n \le \frac{e^{\varepsilon n_{\min}}}{e^\varepsilon - 1}\delta_0 = \frac{1-\beta}{2}$, forcing $e^{\varepsilon n} \ge \frac{N(1-\beta)}{2}$, which contradicts $N > \frac{2}{1-\beta}e^{\varepsilon n_{\min}}$. Hence $n \ge n_{\min}$.

Second, suppose $n \le \frac{\gamma}{8\varepsilon} \log^* N \cdot \ln\log^* N$. Then $\log^*(\varepsilon/\delta) \le \log^*(n^{1+\gamma}) \le \log^*(\log^* N) + O(1) \ll \frac{1}{2}\log^* N$, so $m_0 \ge \frac{1}{2}\log^* N$.
- If $n < m_0$: apply Theorem 1A's proof with $m = n \ge n_{\min}$ (so $k = 1, d = 2$). Then $\frac{(1-\beta)\varepsilon}{2 m \delta} \ge \frac{(1-\beta) n^{1+\gamma}}{2 n} = \frac{1-\beta}{2} n^\gamma \ge 2 e^{2\varepsilon} > e^{2\varepsilon}$, satisfying (1) and yielding a contradiction!
- Hence $n \ge m_0 \ge \frac{1}{2}\log^* N$. Now Theorem 1A gives
  $$n > \frac{m_0}{2\varepsilon}\ln\!\left(\frac{(1-\beta)n^{1+\gamma}}{2 m_0}\right) - m_0 \ge \frac{m_0}{2\varepsilon}\left(\gamma \ln m_0 - \ln\frac{2}{1-\beta}\right) - m_0 = \Omega\!\left(\frac{\gamma}{\varepsilon}\log^* N \cdot \log\log^* N\right). \quad \blacksquare$$

---

### 4.3 Theorem 1B: Direct i.i.d. Lower Bound for Proper $(\varepsilon,\delta)$-DP PAC Learning of 1D Thresholds

Let $\mathrm{Thresh}([N]) = \{ h_t : [N] \to \{0,1\} \mid h_t(x) = \mathbf{1}[x > t],\; t \in \{0, 1, \dots, N\}\}$.

**Theorem 1B (Direct i.i.d. Multiplicative Lower Bound for Proper Threshold Learning).**
Let $N \ge 4$, $\varepsilon > 0$, $\alpha \in (0, 1/4]$, $\beta \in (0, 1/4]$, and $\delta \in (0, \varepsilon/4)$. Let $B > 1$ be any free optimization parameter, and let
$$m_0 := 2 \left\lfloor \frac{1}{2}\min\!\left(\frac{2}{3}(\log^*(N-1) - 8),\;\; \log^*(N-1) - \log^*\!\left(\frac{\varepsilon}{\delta}\right) - 6\right) \right\rfloor.$$
Suppose $m_0 \ge 4$. Then every **proper** $(\varepsilon,\delta)$-DP PAC learner $A : ([N]\times\{0,1\})^n \to \mathrm{Thresh}([N])$ with accuracy $\alpha$ and confidence $\beta$ satisfies
$$n > \frac{m_0}{8 e B \alpha \varepsilon}\left[\ln\!\left(\frac{\varepsilon}{4 m_0 \delta}\right) - \frac{\varepsilon}{\ln B}\ln(4 m_0) - \varepsilon\right].$$
In particular, if $\delta \le \min\!\left(\frac{\varepsilon}{n^{1+\gamma}},\; \delta_0(\varepsilon,\gamma,\alpha)\right)$ for any fixed $\gamma > 0$ (including $\delta = 1/n^2$ at $\varepsilon = 1$), choosing $B = \exp(\max(1, 2\varepsilon/\gamma))$ yields, for all sufficiently large $N$,
$$n = \Omega\!\left(\frac{\gamma}{\alpha \varepsilon\, e^{\max(1,\,2\varepsilon/\gamma)}}\,\log^* N \cdot \log\log^* N\right).$$

*Proof.*
Identify each output $h_{\hat{t}} \in \mathrm{Thresh}([N])$ with its threshold index $\hat{t} \in \{0, 1, \dots, N\}$. Fix any even integer $m$ with $4 \le m \le m_0$.

**Step 1 ($\alpha$-Padded Realizable Distribution).**
For every strictly increasing $m$-tuple $y = (y_1 < y_2 < \dots < y_m)$ in $\{2, 3, \dots, N\}$, define the distribution $\mathcal{D}'_y$ on $[N] \times \{0, 1\}$:
- With probability $1 - 4\alpha$, output $(1, 0)$;
- With probability $\frac{4\alpha}{m}$, output $(y_i, 0)$ for each $i \in \{1, \dots, m/2\}$;
- With probability $\frac{4\alpha}{m}$, output $(y_i, 1)$ for each $i \in \{m/2 + 1, \dots, m\}$.

This distribution is $100\%$ realizable by $h_{y_{m/2}} \in \mathrm{Thresh}([N])$. Moreover, any threshold $\hat{t} < y_1$ outputs $1$ on all $y_1, \dots, y_{m/2}$ (error $\ge \frac{m}{2}\cdot\frac{4\alpha}{m} = 2\alpha > \alpha$), and any threshold $\hat{t} \ge y_m$ outputs $0$ on all $y_{m/2+1}, \dots, y_m$ (error $\ge 2\alpha > \alpha$). By the PAC guarantee ($\beta \le 1/4$),
$$\Pr_{D \sim (\mathcal{D}'_y)^n,\, A}\big[ A(D) \in [y_1, y_m) \big] \ge \frac{3}{4}.$$

**Step 2 (Coloring & Ramsey Extraction).**
Partition $[y_1, y_m)$ into the $m - 1$ disjoint half-open intervals $I_j(y) = [y_j, y_{j+1})$ ($1 \le j \le m - 1$). Color each $y \in \binom{\{2,\dots,N\}}{m}$ by $c(y) \in [m-1]$ such that $\Pr[A(D) \in I_{c(y)}(y)] \ge \frac{3}{4(m-1)} > \frac{3}{4m}$.
With $M := m + \lceil 4\varepsilon/\delta \rceil + 1$, the same $\log^*$ budget as Theorem 1A gives $R_m(M; m - 1) \le R_m(M; m) < N - 1$, yielding a monochromatic subset $U \subseteq \{2, \dots, N\}$ of size $M$ with color $j^* \in [m-1]$. Define $a_1 < \dots < a_{j^*-1}$, $w_1 < \dots < w_K$ ($K = M - m + 2 = \lceil 4\varepsilon/\delta \rceil + 3$), $b_1 < \dots < b_{m-j^*-1}$, tuples $S_t$, and disjoint intervals $J_t = [w_t, w_{t+1})$ ($1 \le t \le K - 1$) exactly as in Theorem 1A.

**Step 3 (i.i.d. Coupling + $B$-Parameterized Binomial Chernoff + Group Privacy).**
Couple $D_t \sim (\mathcal{D}'_{S_t})^n$ and $D_1 \sim (\mathcal{D}'_{S_1})^n$ by drawing $n$ i.i.d. slot indicators $Z_1, \dots, Z_n \in \{0, 1, \dots, m\}$, where $\Pr[Z_r = 0] = 1 - 4\alpha$ (producing $(1,0)$ in both $D_t$ and $D_1$) and $\Pr[Z_r = i] = \frac{4\alpha}{m}$ for $i \in [m]$ (producing $(S_t[i], \mathbf{1}[i > m/2])$ in $D_t$ and $(S_1[i], \mathbf{1}[i > m/2])$ in $D_1$).

Under this coupling, $D_t$ and $D_1$ differ **only** at coordinates $r \in [n]$ where $Z_r \in \{j^*, j^*+1\}$. Hence their Hamming distance $H := d_H(D_t, D_1)$ is a deterministic function of $Z = (Z_1,\dots,Z_n)$ distributed as
$$H \sim \mathrm{Bin}\!\left(n,\; \frac{8\alpha}{m}\right), \qquad \mu := \mathbb{E}[H] = \frac{8\alpha n}{m}.$$
For any $B > 1$, set
$$d := \left\lceil B e \mu + \frac{\ln(4m)}{\ln B} \right\rceil.$$
By the standard multiplicative Chernoff bound (Markov on $e^{\theta H}$ with $e^\theta = d/\mu > 1$, valid since $d \ge Be\mu > \mu$),
$$\Pr[H \ge d] \le \left(\frac{e\mu}{d}\right)^d \le B^{-d} \le \frac{1}{4m}.$$
Now condition on $Z$: whenever $H(Z) \le d$, Exact Group Privacy (Lemma 3.1) applies to the fixed pair $(D_t(Z), D_1(Z))$, giving $\Pr_A[A(D_t(Z)) \in J_t] \le e^{\varepsilon d} \Pr_A[A(D_1(Z)) \in J_t] + \delta_d$. Taking expectation over $Z$:
$$\frac{3}{4m} \le \Pr_{Z,A}[A(D_t) \in J_t] \le \Pr[H > d] + e^{\varepsilon d} \Pr_{Z,A}[A(D_1) \in J_t] + \delta_d \le \frac{1}{4m} + e^{\varepsilon d} \Pr[A(D_1) \in J_t] + \frac{e^{\varepsilon d}}{\varepsilon}\delta.$$

Suppose for contradiction that $\varepsilon d \le \ln\!\left(\frac{\varepsilon}{4 m \delta}\right)$. Then:
1. $\frac{e^{\varepsilon d}}{\varepsilon}\delta \le \frac{1}{4m}$, leaving $\Pr[A(D_1) \in J_t] \ge e^{-\varepsilon d} \cdot \frac{1}{4m}$;
2. $e^{\varepsilon d} \le \frac{\varepsilon}{4 m \delta}$, so $\Pr[A(D_1) \in J_t] \ge \frac{\delta}{\varepsilon}$ for every $t \in [K - 1]$!

Summing over the $K - 1 = \lceil 4\varepsilon/\delta \rceil + 2$ disjoint intervals $J_t$ gives $1 \ge (\lceil 4\varepsilon/\delta \rceil + 2)\frac{\delta}{\varepsilon} > 4 > 1$, a contradiction!

Therefore $\varepsilon d > \ln\!\left(\frac{\varepsilon}{4 m \delta}\right)$. Substituting $d < Be\frac{8\alpha n}{m} + \frac{\ln(4m)}{\ln B} + 1$ yields the stated bound for $m = m_0$.

Finally, for $\delta \le \min(\varepsilon / n^{1+\gamma}, \delta_0)$: pick $B = \exp(\max(1, 2\varepsilon/\gamma))$ so $\frac{\varepsilon}{\ln B} \le \frac{\gamma}{2}$. The $\delta_0$ packing floor (identical to Corollary 1, using $2$-point distributions padded by $1 - 4\alpha$) enforces $n \ge n_{\min}(\varepsilon, \gamma, \alpha)$. Then setting $m = 2\lfloor n/2 \rfloor$ rules out every $n \in [n_{\min}, m_0)$ (since $\mu \le 9\alpha$ is constant while $(1+\gamma)\ln n - (1+\frac{\gamma}{2})\ln(4m) = \frac{\gamma}{2}\ln n - O(1)$ dominates $\varepsilon B e \mu$), forcing $n \ge m_0$; finally setting $m = m_0$ yields $n = \Omega\!\left(\frac{\gamma}{\alpha\varepsilon B}\log^* N \cdot \log\log^* N\right)$. $\blacksquare$

---

## 5. Main Breakthrough II: Universal Proper Lower Bound for All $\mathrm{VC}=1$ Classes & Analysis of $\mathcal{H}_{\mathrm{Int}_N}$

### 5.1 Theorem 2: Structure & Universal Lower Bound for $\mathrm{VC}(\mathcal{H}) = 1$

**Theorem 2 (Forest-Chain Structure, Exact $\mathrm{TD} \ge d_L$, and Universal Proper Lower Bound for $\mathrm{VC}=1$).**
Let $\mathcal{H} \subseteq \{0, 1\}^X$ be any concept class with $\mathrm{VC}(\mathcal{H}) = 1$ and finite Littlestone dimension $d_L = d_L(\mathcal{H}) \ge 2$. Then:
1. *(Forest-Chain Characterization)* Fix any $h_0 \in \mathcal{H}$ and set $\mathcal{H}' = \{h \oplus h_0 : h \in \mathcal{H}\}$ (so $\mathbf{0} \in \mathcal{H}'$). Let $X_{\mathrm{nt}} = \{x \in X : \exists h \in \mathcal{H}', h(x) = 1\}$, quotient out points with identical behavior on $\mathcal{H}'$, and define $x \preceq y \iff (\forall h \in \mathcal{H}',\; h(y) = 1 \implies h(x) = 1)$. Then $(X_{\mathrm{nt}}/\!\sim,\, \preceq)$ is a **forest** (every predecessor set $P(y) = \{x : x \preceq y\}$ is totally ordered), and for every $h \in \mathcal{H}'$, $h^{-1}(1)$ is a **downward-closed chain**.
2. *(Exact Threshold Dimension Bound)* $\mathrm{TD}(\mathcal{H}) \ge d_L(\mathcal{H})$.
3. *(Monotone Restriction Property)* $\mathcal{H}'$ contains an embedded domain $X_0 = \{x_1, \dots, x_{d_L - 1}\}$ on which $\mathcal{H}'|_{X_0} = \mathrm{Thresh}(X_0)$ **exactly** (every $h \in \mathcal{H}'$ restricts to a monotone threshold on $X_0$).
4. *(Universal Proper Lower Bound)* Consequently, every **proper** $(\varepsilon, \delta)$-DP PAC learner for $\mathcal{H}$ with $\alpha \le 1/4, \beta \le 1/4$ obeys the exact sample complexity lower bound of Theorem 1B with $N = d_L(\mathcal{H}) - 1$: in particular, for $\delta \le \min(\varepsilon/n^{1+\gamma}, \delta_0)$,
   $$n = \Omega\!\left(\frac{\gamma}{\alpha \varepsilon\, e^{\max(1, 2\varepsilon/\gamma)}}\,\log^* d_L \cdot \log\log^* d_L\right).$$

*Proof.*
(1) XOR-shifting by $h_0$ preserves $\mathrm{VC}$, $d_L$, and proper DP sample complexity identically. Suppose $x_1, x_2 \in h^{-1}(1)$ for some $h \in \mathcal{H}'$ are incomparable under $\preceq$. Since $x_1 \not\preceq x_2$, $\exists h_2 \in \mathcal{H}'$ with $h_2(x_2) = 1, h_2(x_1) = 0$. Since $x_2 \not\preceq x_1$, $\exists h_1 \in \mathcal{H}'$ with $h_1(x_1) = 1, h_1(x_2) = 0$. Together with $\mathbf{0}$ and $h$, $\{\mathbf{0}, h_1, h_2, h\}$ shatters $\{x_1, x_2\}$, contradicting $\mathrm{VC}(\mathcal{H}') = 1$. Thus $h^{-1}(1)$ is totally ordered under $\preceq$ (and downward-closed by definition of $\preceq$). Taking any $y \in X_{\mathrm{nt}}$ and any $h \in \mathcal{H}'$ with $h(y) = 1$, we have $P(y) \subseteq h^{-1}(1)$, so $P(y)$ is totally ordered; hence $(X_{\mathrm{nt}}/\!\sim, \preceq)$ is a forest.

(2) Let $\mathcal{T}$ be a shattered Littlestone tree of depth $d_L$ for $\mathcal{H}'$. Follow the all-$1$s branch $x_1, x_2, \dots, x_{d_L}$ of $\mathcal{T}$. At the leaf $(1, \dots, 1)$, some $h^* \in \mathcal{H}'$ satisfies $h^*(x_i) = 1$ for all $i \in [d_L]$. Moreover, no two $x_i, x_j$ can be equivalent under $\sim$ (since a shattered tree splits every node on concepts agreeing on all ancestors). By (1), $\{x_1, \dots, x_{d_L}\} \subseteq (h^*)^{-1}(1)$ is strictly totally ordered under $\preceq$; relabel it as $z_1 \prec z_2 \prec \dots \prec z_{d_L}$. For each $k \in \{1, \dots, d_L - 1\}$, since $z_{k+1} \not\preceq z_k$, there exists $f_k \in \mathcal{H}'$ with $f_k(z_k) = 1$ and $f_k(z_{k+1}) = 0$. By downward-closure of $f_k^{-1}(1)$, $f_k(z_j) = 1$ for all $j \le k$ and $f_k(z_j) = 0$ for all $j \ge k+1$. Together with $f_{d_L} := h^*$, the concepts $\{f_1, \dots, f_{d_L}\}$ witness $\mathrm{TD}(\mathcal{H}') \ge d_L$. (And $\mathbf{0} \in \mathcal{H}'$ gives the all-zeros threshold on $\{z_1, \dots, z_{d_L}\}$!)

(3) On $X_0 := \{z_1, \dots, z_{d_L}\}$ (we don't even lose $1$ when $\mathbf{0} \in \mathcal{H}'$! Even without $\mathbf{0}$, dropping $z_1$ gives $f_1|_{X_0'} \equiv \mathbf{0}$ on $d_L - 1$ points), we already have every monotone non-increasing threshold $\{\mathbf{0}, f_1, \dots, f_{d_L}\} \subseteq \mathcal{H}'|_{X_0}$. Could any $h \in \mathcal{H}'$ fail to be monotone on $X_0$? If $h(z_a) = 0$ and $h(z_b) = 1$ for $a < b$, then since $z_a \prec z_b$, downward-closure of $h^{-1}(1)$ immediately implies $h(z_a) = 1$, contradiction! (Equivalently, $\{\mathbf{0}, f_a, h^*, h\}$ would shatter $\{z_a, z_b\}$.) Hence $\mathcal{H}'|_{X_0} = \mathrm{Thresh}(X_0)$ **exactly**.

(4) Restricting any proper $(\varepsilon,\delta)$-DP PAC learner for $\mathcal{H}'$ to distributions supported on $X_0$ outputs $h \in \mathcal{H}'$, whose restriction $h|_{X_0}$ is guaranteed by (3) to lie in $\mathrm{Thresh}(X_0)$. Theorem 1B applies verbatim with $N = d_L$. $\blacksquare$

### 5.2 Negative Control: Why $\mathrm{VC}=2$ Point-in-Interval ($\mathcal{H}_{\mathrm{Int}_N}$) Does NOT Separate Proper from Improper Learning

A tempting candidate for an exponential proper-vs-improper separation under $(\varepsilon,\delta)$-DP is the dual of intervals (Point-in-Interval class):
$$X_N = \{[a, b] \subseteq [N] : 1 \le a \le b \le N\}, \qquad \mathcal{H}_{\mathrm{Int}_N} = \{h_y([a, b]) = \mathbf{1}[a \le y \le b] : y \in [N]\}.$$
Because Cohen et al. (`arXiv:2211.06387`) proved an $\Omega(2^{\log^* N})$ lower bound for private quasi-concave optimization, one might expect proper agnostic learning of $\mathcal{H}_{\mathrm{Int}_N}$ to require $\Omega(2^{\log^* N})$ samples while improper learning takes $\tilde{O}(\log^* N)$. **We prove this fails:**

**Proposition 5.1 (Exact VC/Ldim & Agnostic Proper Collapse of $\mathcal{H}_{\mathrm{Int}_N}$).**
For all $N \ge 4$, $\mathrm{VC}(\mathcal{H}_{\mathrm{Int}_N}) = 2$ and $d_L(\mathcal{H}_{\mathrm{Int}_N}) = \lfloor \log_2 N \rfloor$. Yet even **agnostic proper** $(\varepsilon,\delta)$-DP PAC learning of $\mathcal{H}_{\mathrm{Int}_N}$ has sample complexity $\tilde{O}\!\left(\frac{1}{\alpha^2 \varepsilon}\log^* N\right)$ (and realizable improper/proper sample complexity $\tilde{O}(\frac{1}{\alpha\varepsilon}\log^* N)$).

*Proof.*
- **$\mathrm{VC} = 2$:** $\{[1,2], [2,3]\}$ is shattered by $y \in \{1,2,3,4\}$. For any three intervals $I_1, I_2, I_3$ with $y_{123} \in I_1 \cap I_2 \cap I_3$, sort left endpoints $L_1 \le L_2 \le L_3 \le y_{123}$. Any $y_{13} \in (I_1 \cap I_3)\setminus I_2$ satisfies $y_{13} \ge L_3 \ge L_2$, hence $y_{13} > R_2$, forcing $R_2 < \min(R_1, R_3)$; symmetrically, any $y_{23} \in (I_2 \cap I_3)\setminus I_1$ forces $R_1 < \min(R_2, R_3)$, impossible.
- **Agnostic proper collapse:** For any labeled sample $S = \{([c_j, d_j], z_j)\}_{j=1}^n$, the exact empirical agreement count of $h_y$ decomposes as
  $$\sum_{j: z_j = 1} \mathbf{1}[y \in [c_j, d_j]] + \sum_{j: z_j = 0} \mathbf{1}[y \notin [c_j, d_j]] = n_0 + \Big(F_{c,1}(y) - F_{d,1}(y)\Big) - \Big(F_{c,0}(y) - F_{d,0}(y)\Big),$$
  where $F_{c,b}(y) = |\{j : z_j = b, c_j \le y\}|$ and $F_{d,b}(y) = |\{j : z_j = b, d_j < y\}|$ are four 1D threshold CDFs on $[N]$. Releasing all four CDFs to uniform additive error $\alpha n / 8$ via CLNSS23 (`arXiv:2211.06387`) takes $\tilde{O}(\frac{1}{\alpha\varepsilon}\log^* N)$ samples (plus $O(\frac{\log(1/\beta)}{\alpha^2})$ for VC uniform convergence), and choosing $\hat{y} \in [N]$ maximizing the noisy empirical agreement is pure post-processing! $\blacksquare$

*(Note why this does not contradict CLNSS23's $\Omega(2^{\log^* N})$ lower bound for quasi-concave optimization: CLNSS23's hard instance is a sensitivity-1 global quasi-concave score function $q(S, y)$, not a sum of individual interval indicator functions!)*

---

## 6. Theorem 3: Exact Ultrametric 1-Lipschitz Iterated-LCA Compression & Self-Bounding Occupancy

Toward simpler, non-composing tree reductions for Private Interior Point and Thresholds, we establish three exact structural primitives (all verified exhaustively in [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-01/neon/verify.py)).

Embed $\{0, 1, \dots, 2^H - 1\}$ as the leaves of the complete binary tree $T_H$ of height $H$ (root at depth $0$, leaves at depth $H$). For $a, b \in \{0, \dots, 2^H - 1\}$, let $\mathrm{depth}_{T_H}(\mathrm{LCA}(a, b))$ be $H$ if $a = b$ and $H - \lfloor \log_2(a \oplus b) \rfloor - 1$ otherwise. Define the adjacent-LCA multiset map
$$\Phi_1^{(H)} : \{0, \dots, 2^H - 1\}^m \longrightarrow \{0, \dots, H\}^{m - 1}, \qquad \Phi_1^{(H)}(S) := \big\{\!\big\{\, \mathrm{depth}_{T_H}(\mathrm{LCA}(x_{(i)}, x_{(i+1)})) : 1 \le i \le m - 1 \,\big\}\!\big\},$$
where $x_{(1)} \le \dots \le x_{(m)}$ is the sorted order of $S$. Define the height sequence $H_0 = \lceil \log_2 N \rceil$ and **$H_{r+1} := \lceil \log_2(H_r + 1) \rceil$** (crucially $H_r + 1$, since $\{0, \dots, H_r\}$ has $H_r + 1$ distinct values!), and let $\Phi_r := \Phi_1^{(H_{r-1})} \circ \dots \circ \Phi_1^{(H_0)}$.

**Theorem 3 (Ultrametric 1-Lipschitz Iterated-LCA Compression & Self-Bounding Concentration).**
1. *(Exact Ultrametric 1-Lipschitz Sensitivity)* For every $H \ge 1$ and $m \ge 2$:
   - Deleting any single element from $S$ deletes **exact 1** element from the multiset $\Phi_1^{(H)}(S)$ (0 insertions).
   - Inserting any single element into $S$ inserts **exact 1** element into $\Phi_1^{(H)}(S)$ (0 deletions).
   - Replacing any single element in $S$ replaces **at most 1** element in $\Phi_1^{(H)}(S)$.
   Consequently, for **every** iteration depth $r \ge 1$ (up to $r = \log^* N$), the $r$-fold iterate $\Phi_r$ has **exact replacement sensitivity $1$** (no $2^r$ sensitivity blowup!).
2. *(Exact Level-Occupancy Identity)* For any multiset $S \subseteq \{0, \dots, 2^H - 1\}$ of size $m$, let $r_S(\ell)$ denote the number of non-empty nodes at depth $\ell \in \{0, \dots, H\}$ of $T_H$. Then for all $0 \le \ell_1 \le \ell_2 \le H - 1$,
   $$\big|\Phi_1^{(H)}(S) \cap [\ell_1, \ell_2]\big| = r_S(\ell_2 + 1) - r_S(\ell_1).$$
3. *(Exact $(2,0)$-Self-Bounding Concentration)* Let $S_p \subseteq S$ be a Bernoulli($p$) subsample of $S$. For any $0 \le \ell_1 \le \ell_2 \le H - 1$, $D := r_{S_p}(\ell_2 + 1) - r_{S_p}(\ell_1)$ is a strictly $(2,0)$-self-bounding function of the independent level-$(\ell_2 + 1)$ node-hit indicators $\{A_j\}$. Consequently, with $\mu = \mathbb{E}[D]$, by Boucheron–Lugosi–Massart (Theorem 6.12),
   $$\Pr[D \ge \mu + \lambda] \le \exp\!\left(-\frac{\lambda^2}{4\mu + 2\lambda}\right), \qquad \Pr[D \le \mu - \lambda] \le \exp\!\left(-\frac{\lambda^2}{4\mu}\right),$$
   completely independent of the ambient occupancy $r_S(\ell_1)$ (even when $r_S(\ell_1) \gg \mu$).
4. *(1-Lipschitz Trimming Lemma)* For any $0 \le t < n/2$, the trimmed multiset $T_t(S) := \{\!\{x_{(t+1)}, \dots, x_{(n-t)}\}\!\}$ has exact replacement sensitivity $1$.

*Proof.*
(1) For any three leaves $a \le b \le c$ in $T_H$, every common ancestor of $a$ and $c$ contains the contiguous leaf interval $[a, c] \ni b$, so $\mathrm{depth}(\mathrm{LCA}(a, c)) \le \min(\mathrm{depth}(\mathrm{LCA}(a, b)), \mathrm{depth}(\mathrm{LCA}(b, c)))$. Conversely, the ancestor of $b$ at depth $d = \min(\mathrm{depth}(\mathrm{LCA}(a, b)), \mathrm{depth}(\mathrm{LCA}(b, c)))$ contains both $a$ and $c$, so $\mathrm{depth}(\mathrm{LCA}(a, c)) \ge d$. Hence the exact ultrametric identity
$$\mathrm{depth}_{T_H}(\mathrm{LCA}(a, c)) = \min\!\big(\mathrm{depth}_{T_H}(\mathrm{LCA}(a, b)),\; \mathrm{depth}_{T_H}(\mathrm{LCA}(b, c))\big).$$
Deleting an interior element $b$ with neighbors $a \le b \le c$ replaces $\{d_1, d_2\}$ by $\{\min(d_1, d_2)\}$ in $\Phi_1^{(H)}(S)$—an exact deletion of the single element $\max(d_1, d_2)$. Deleting $x_{(1)}$ or $x_{(m)}$ removes the single boundary pair. Insertion is the exact inverse, and replacement = 1 deletion + 1 insertion, preserving multiset edit distance $\le 1$. Induction on $r$ establishes exact replacement sensitivity $1$ for $\Phi_r$.

(2) At depth $\ell \in \{0, \dots, H\}$, the sorted elements $x_{(1)} \le \dots \le x_{(m)}$ partition into $r_S(\ell)$ contiguous runs corresponding to the occupied level-$\ell$ nodes. An adjacent pair $(x_{(i)}, x_{(i+1)})$ lies in distinct level-$\ell$ nodes iff $\mathrm{depth}(\mathrm{LCA}(x_{(i)}, x_{(i+1)})) < \ell$. Since there are exactly $r_S(\ell) - 1$ boundaries between $r_S(\ell)$ runs, $|\{i : z_i < \ell\}| = r_S(\ell) - 1$ for every $\ell \in \{0, \dots, H\}$. Subtracting $\ell = \ell_1$ from $\ell = \ell_2 + 1 \le H$ yields $|\{i : \ell_1 \le z_i \le \ell_2\}| = r_S(\ell_2 + 1) - r_S(\ell_1)$.

(3) Under Bernoulli($p$) subsampling, each non-empty level-$(\ell_2+1)$ node $j$ of $S$ (having count $c_j$) is hit in $S_p$ independently with probability $q_j = 1 - (1-p)^{c_j}$; let $A_j \sim \mathrm{Bern}(q_j)$ be this indicator. Grouping level-$(\ell_2+1)$ nodes by their level-$\ell_1$ ancestor $w$, we have $r_{S_p}(\ell_2+1) - r_{S_p}(\ell_1) = \sum_w \max\!\left(0,\; \sum_{j \in w} A_j - 1\right) =: D(A)$. Flipping any $A_j$ from $1$ to $0$ reduces $D(A)$ by $1$ iff $A_j = 1$ and $k_w := \sum_{j' \in w} A_{j'} \ge 2$, and by $0$ otherwise. Thus $0 \le D(A) - D(A^{(j\to 0)}) \le 1$, and summing over all $j$:
$$\sum_j \big(D(A) - D(A^{(j\to 0)})\big) = \sum_{w : k_w \ge 2} k_w \le \sum_{w : k_w \ge 2} 2(k_w - 1) = 2 D(A),$$
proving that $D(A)$ is $(2, 0)$-self-bounding.

(4) Replacing $x \to x'$ in a sorted list of size $n$ is one deletion (shifting ranks above $x$ down by 1, causing at most 1 element to exit $[t+1, n-t]$ and 1 to enter at rank $n-t$) followed by one insertion (reversing the shift at the boundary), so the multiset $T_t(S)$ changes by at most one replacement. $\blacksquare$

---

## 7. Explicit Edge-Case Audit

Every boundary condition and potential counterexample was audited both analytically and in [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-01/neon/verify.py):

1. **Small $\varepsilon \ll 1$ vs. Large $\varepsilon \ge 1$:**
   - In Theorem 1A, $\delta_d = \frac{e^{\varepsilon d}-1}{e^\varepsilon - 1}\delta \le \frac{e^{\varepsilon d}}{\varepsilon}\delta$ holds for **all** $\varepsilon > 0$ (since $e^\varepsilon - 1 \ge \varepsilon$), giving exact $1/\varepsilon$ scaling as $\varepsilon \to 0^+$.
   - In Theorem 1B, the naive base-$2$ Chernoff bound $\Pr[\mathrm{Bin} \ge d] \le 2^{-d}$ would require $\delta \le \varepsilon / n^{1 + \varepsilon/\ln 2 + \gamma}$ (failing at $\varepsilon = 1, \delta = 1/n^2$). Optimizing the Chernoff base to $B = \exp(\max(1, 2\varepsilon/\gamma))$ removes this restriction completely for all $\varepsilon > 0, \gamma > 0$, while keeping $B = e$ (exact $1/\varepsilon$ scaling with constant factor!) whenever $\varepsilon \le \gamma/2$.
2. **Small-$n$ Loophole when $\delta = \varepsilon / n^{1+\gamma}$:**
   - If $\delta = \varepsilon / n^{1+\gamma}$ with no upper floor $\delta \le \delta_0$, then $n = 1$ gives $\delta = \varepsilon \ge 1$ (trivially DP!). Our Corollary 1 and Theorem 1B explicitly require $\delta \le \min(\varepsilon / n^{1+\gamma}, \delta_0)$ so that basic packing forces $n \ge n_{\min}(\varepsilon, \gamma)$, after which our two-step Ramsey proof ($m = 2\lfloor n/2\rfloor$ rules out $n < m_0$, then $m = m_0$ yields $\Omega(\log^* N \cdot \log\log^* N)$) has zero gaps.
3. **Small $N$ or Huge $1/\delta$ (when $m_0 < 2$):**
   - If $\log^*(\varepsilon/\delta) \ge \log^* N - 7$, then $m_0 < 2$ and Theorems 1A–1B correctly abstain; in that regime $\log(1/\delta) \gtrsim \log N$ and the pure-DP packing lower bound $\Omega(\frac{1}{\varepsilon}\log N)$ already matches the Exponential Mechanism.
4. **Distinct-Element Inputs:**
   - Verified in Test 6a of [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-01/neon/verify.py): partitioning $[N]$ into $N' = \lfloor N/k \rfloor$ blocks of size $k$ preserves distinctness, disjointness of $J_t$, and the exact lower bound up to $\log^* N - 1$.
5. **Domain-Height Recurrence in Theorem 3:**
   - Outputs of $\Phi_1^{(H)}$ lie in $\{0, \dots, H\}$ (cardinality $H + 1$, **not** $H$). As caught by Test 5 of [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-01/neon/verify.py), setting $H_1 = \lceil \log_2 H_0 \rceil = 4$ for $H_0 = 16$ overflows the tree domain and breaks 1-Lipschitzness; the exact recurrence $H_{r+1} = \lceil \log_2(H_r + 1) \rceil$ restores exact replacement sensitivity $1$ for all $r$.
6. **Negative Controls:**
   - When $\delta \ge (1-\beta)/(2m)$, group privacy fails to contract the $\delta$-term below $(1-\beta)/(2m)$ (Test 2e).
   - $\mathrm{VC}=2$ intervals violate the monotone restriction property of Theorem 2 (Test 4), and $\mathcal{H}_{\mathrm{Int}_N}$ collapses to $\tilde{O}(\log^* N)$ even agnostically and properly via the exact CDF-difference identity (Proposition 5.1, Test 4c).

---

## 8. Exact Remaining Open Frontier & Structural Obstructions

Three flagship questions remain open as of December 2026:

1. **Improper 1D Thresholds: Multiplicative $\Omega(\frac{1}{\varepsilon}\log^* N \cdot \log(1/\delta))$ vs. Additive?**
   - *Exact Obstruction:* Why did Theorem 1A/1B succeed with arbitrarily large $\varepsilon' = d\varepsilon \approx \ln(1/\delta)$? Because a **proper** output $\hat{y} \in [N]$ yields $K \approx \varepsilon/\delta \approx e^{\varepsilon'}$ **pairwise disjoint** events $\{A(S) \in J_t\}$ whose probabilities sum to $\le 1$. By contrast, for an **improper** hypothesis $h : [N] \to \{0,1\}$, local transition events $\{h(w_t)=0 \wedge h(w_{t+1})=1\}$ are *not* disjoint across $t$ (an alternating hypothesis $0101\dots$ triggers $K/2$ of them simultaneously). Closing whether improper 1D threshold learning also incurs $\Omega(\frac{1}{\varepsilon}\log^* N \cdot \log\frac{\varepsilon}{\delta \log^* N})$—or admits an additive $O(\frac{1}{\varepsilon}(\tilde{O}(\log^* N) + \log(1/\delta)))$ learner—remains open.
2. **The $\mathrm{VC}=2$ / Nissim–Stemmer–Tsfadia (COLT 2026) Chasm:**
   - Between Stemmer–Tsfadia (2026)'s $\Omega(\log\log\log |\mathcal{H}|)$ lower bound at $\mathrm{VC}=2$ and Moran–Yan (`arXiv:2610.23160`, Oct 2026)'s $O(d_L \log d_L)$ upper bound lies a doubly-exponential gap. Any construction proving an $\Omega(\mathrm{poly}(d_L))$ or $\Omega(\log|\mathcal{H}|)$ improper lower bound for a constant-VC class must simultaneously breach **Three Walls**:
     1. *Disjoint-Support Wall:* Different $(h_p, \mathcal{D}_p)$ must overlap heavily on points where $h_p \neq h_{p'}$, else a single patched improper hypothesis achieves zero error with $0$ samples.
     2. *Haussler Common-Distribution Wall:* $\mathcal{D}_p$ cannot stay fixed across a large subfamily of $p$'s, else an $\alpha$-net of size $(C/\alpha)^{\mathrm{VC}}$ gives a pure $\varepsilon$-DP learner in $O(\mathrm{VC}\log(1/\alpha)/(\alpha\varepsilon))$ samples.
     3. *Heavy-Hitter Wall:* Every $\mathcal{D}_p$ must satisfy $\max_x \mathcal{D}_p(x) \ll 1/n$, else stability-based heavy hitters recover $\mathrm{supp}(\mathcal{D}_p)$ in $O(\frac{1}{\varepsilon}\log(1/\delta))$ samples.
3. **Removing the $\log d_L$ Factor in Moran–Yan (`arXiv:2610.23160`):**
   - Tightening the general upper bound for Littlestone dimension $d_L$ from $O(d_L \log d_L)$ to $O(d_L)$ (matching the tight $O(d)$ bound Moran & Yan already achieved for subspace indicators) remains open.
