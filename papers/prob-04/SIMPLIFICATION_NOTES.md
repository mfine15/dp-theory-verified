# Simplification and Tightening Notes

**Compiled Manuscript:** [`paper.tex`](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-04/paper.tex) $\to$ [`paper.pdf`](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-04/paper.pdf)
**Build Status:** Compiled cleanly with `/opt/homebrew/bin/tectonic paper.tex` (exit code `0`, zero undefined references or citations, zero warnings on final pass).
**Page Count:** **16 pages** (`article`, `11pt`, `1in` margins, balanced final page).

---

## Summary of Mathematical Tightenings and Proof Simplifications

### 1. Theorem 1a (Universal Distributional Packing Upper Bound)
- **Eliminated the multi-case peeling inequality:** Replaced the case-split inequality $\min(a - a', b - b') \ge \min(a,b) - \min(a',b) - \min(a,b')$ with the single-line inequality $\min(a - a', b - b') \ge \min(a,b) - a' - b'$ (valid for all $a, b \in \bR$ and $a', b' \ge 0$), since the overlap preservation step already bounds $\tilde{D}_j(x) \le D_{i_t}^{(t)}(x)\mathbf{1}[x \in B_k]$ directly without invoking the $D_k^{(t)}$ argument.
- **Removed the factor-of-2 diameter loss via Haussler net centers:** Instead of choosing an arbitrary representative $j_0 \in S_{t+1}$ and paying a factor of $2$ through the triangle inequality, we take a maximal subset $\{h_1, \dots, h_m\}$ with pairwise $L_1(\bar{D}_t)$-distance strictly greater than $\delta_0$ (matching Haussler's Corollary 1 with zero strict/non-strict ambiguity) and use the cluster's net center $h^* = h_a \in \mathcal{C}$ directly as the reference concept. This halves the radius directly to $D_{i_t}^{(t)}(B_j) \le \delta_0$.
- **Exact mass-drop summation and sharper termination ($\gamma_T \le W_T$):** Using the exact identity $\sum_{t=0}^{T-1}(2t+1) = T^2$ and noting that $|S_T| \ge 2$ forces $\gamma_T \le \Delta(D_j^{(T)}, c_j; D_k^{(T)}, c_k) \le D_j^{(T)}(\mathcal{X}) \le W_T$ (rather than only $0 \le W_T$), we tighten the recursion parameters to
  $$T := \lceil 2/\gamma \rceil - 1, \qquad \delta_0 := \frac{\gamma}{2(T+1)}, \qquad K := e(v+1)\!\left(\frac{4e(T+1)}{\gamma}\right)^v.$$
  This reduces the recursion depth by $1$ (to $T < 2/\gamma$) and shrinks the base inside the $v$-th power of $K$ by a factor of **$8\times$** (from $32e\lceil 2/\gamma\rceil/\gamma$ down to $4e\lceil 2/\gamma\rceil/\gamma$), while making the contradiction $W_T - \gamma_T = 1 - \frac{(T+1)\gamma}{2} - \frac{\gamma}{2(T+1)} < 0$ a single closed-form line. Also used $D_i^{(t)} \le D_i$ pointwise to obtain $w_t \le 1$ immediately.

### 2. Theorem 1b (Matching Lower Bound)
- **Doubled the exponent and widened $\gamma$:** Optimizing the Gilbert–Varshamov relative minimum distance from $\theta = 1/4$ to $\theta = 1/2$ ($d_{\min} := \lceil v/2 \rceil$, $k := \lfloor \frac{1}{2\gamma} \rfloor$, $q := 2^k$) sharpens the lower bound from $M \ge 2^{\frac{v}{32\gamma}}$ (for $\gamma \in (0, 1/8]$) to
  $$M \ge 2^{\frac{v}{16\gamma}} \qquad \text{for all } v \ge 1 \text{ and } \gamma \in (0, 1/6],$$
  via the exact identity $\frac{k}{2} - 1 = \frac{k+1}{8} + \frac{3(k-3)}{8} \ge \frac{k+1}{8} > \frac{1}{16\gamma}$ for $k \ge 3$.
- **Unified across all $v \ge 1$:** Because $d_{\min} - 1 = \lceil v/2 \rceil - 1 \le v/2$ holds for every integer $v \ge 1$, the Hamming ball bound $\le 2^v q^{v/2}$ works uniformly without a separate $v \in \{1, 2, 3\}$ case split.
- **Explicit midpoint distinctness:** Added a one-line $2$-adic valuation check ($m(\ell,p) + 1 = (2p+1)2^{k-\ell-1}$ has $v_2 = k - \ell - 1$) verifying that all $vk$ support points of $D_t$ are pairwise distinct.

### 3. Lemma 1, Corollary 1, and Scope / Counterexamples
- **Lemma 1:** Noted explicitly that $\Delta(D_1, c_1; D_2, c_2)$ is independent of the dominating measure $\mu$, kept the sharp bidirectional implication $\Delta > 2\alpha \implies \alpha\text{-conflict} \implies \Delta > \alpha$, and gave the sharpness example for any $\alpha \in (0, 1/2)$ (and noted sharpness of $2\alpha$ when split across two points of mass $\alpha$).
- **Corollary 1:** Scoped cleanly to any finite $2r$-separated subset $\mathcal{P}_0 \subseteq \mathcal{P}$ (removing any implicit finiteness assumption on $\mathcal{P}$).
- **Tightened the $\mathbb{F}_p^2$ lines argument (Section 3.4):** Replaced the informal "second-moment count" phrasing with a self-contained one-line Bonferroni / pairwise-intersection count: $|A| \ge m(1-2\alpha)p - \binom{m}{2}$ for any $m$ lines in $\mathcal{L}_h$, forcing $|\mathcal{L}_h| < 0.8p$ for all $p \ge 9$ at $\alpha = 1/10$ (an $O(1/p)$ fraction of the $p^2 + p$ lines).
- **Self-contained VC-2 $\chi(G_{1/4}) = 1$ vs. $\Omega(q)$-cover proof (Section 3.4):** Included the explicit Hoeffding + union bound calculation ($\binom{q^2+q}{16q} e^{-2q^2} \le e^{-q^2} < 2^{-q^2}$) so the unbounded-gap counterexample is completely verified in place.

### 4. Lemma 2 and Theorem 2 (One-Sided Structural Exponential Mechanism)
- **Lemma 2:** Explicitly handled the $L = 0$ boundary case in the Rademacher symmetrization step.
- **Modular Master Criterion in Theorem 2(a)–(b):** Factored out the core privacy–utility argument as **Theorem 2(a)** (any monotone candidate system with $Z_{\mathrm{new}} \le \frac{\delta}{e^\eps + 1} Z_{\mathrm{surv}}$ and $\Lambda \ge \ln(An/R)$ is unconditionally $(\eps,\delta)$-DP under substitution adjacency and $(\alpha,\beta)$-PAC when $\frac{\alpha\eps n}{4} \ge R(1+\Lambda) + \ln(2/\beta)$ and $n \ge n_{\mathrm{UC}}$). This eliminates proof duplication between Theorem 2(b) and Theorem 3(2)'s graded binomial multiplicity bound.
- **Cleaned up constants:** Simplified the $\Lambda_1$ bound from $\frac{3}{2}\eps\max(\Delta, 1)$ to $\eps(\Delta + 1)$ using $1 + \Lambda_1 \le 1 + \eps(\frac{\Delta}{2} + 1) + \ln\frac{2B}{\delta} \le \eps(\Delta + 1) + \ln\frac{2eB}{\delta}$ (explicitly tracking the $+1$ in $1 + \Lambda_1$), and trimmed redundant intersection notation in Definition 1 ($\pi_z : \mathcal{K}(S) \setminus \mathcal{K}(S_0) \to \mathcal{K}(S_0)$).

### 5. Theorem 3 (Rank-$\le d$ Matroid Flats and $k$-Unions)
- **Canonical parent map $\pi_z(F) := \mathrm{cl}(S_0^+ \cap F)$:** Replaced the generator-dependent parent $W = \mathrm{cl}(A \setminus \{x\})$ and proof-by-contradiction Steinitz exchange argument with the canonical parent $\pi_z(F) := \mathrm{cl}(S_0^+ \cap F)$. This makes $S_0^+ \cap F \subseteq W$ tautological, $F = \mathrm{cl}(W \cup \{x\})$ a one-line closure inclusion, and $\mathrm{rank}(W) = \mathrm{rank}(F) - 1$ an immediate consequence of matroid rank augmentation (Steinitz exchange), while naturally encompassing finitary matroids of arbitrary (finite or infinite) rank, loops, and parallel elements.
- **Clean Theorem 3(2) proof:** Directly invokes Theorem 2(a) after the 3-line graded binomial multiplicity bound $Z_{\mathrm{new}} \le e^{\eps'}((1 + e^{-\Lambda})^k - 1) Z_{\mathrm{surv}} \le \frac{\delta}{e^\eps + 1} Z_{\mathrm{surv}}$, paired with multinomial rank counting and Lemma 2's growth-function uniform convergence bound.

### 6. Manuscript Polish and Attribution
- Stripped all internal scratchpad, verdict, audit, and script meta-commentary; structured `paper.tex` as a standalone COLT/STOC-style manuscript with exact numbering matching the results (**Lemma 1**, **Theorem 1a**, **Theorem 1b**, **Corollary 1**, **Lemma 2**, **Definition 1**, **Theorem 2**, **Theorem 3**).
- Preserved accurate late-2026 attribution throughout: Moran–Yan (`arXiv:2610.23160`), Stemmer–Tsfadia (`arXiv:2611.39890`), Dharangutte–Sanyal (`arXiv:2610.41980`), Nissim–Stemmer–Tsfadia (COLT 2026), Lyu (STOC 2026, `arXiv:2510.00076`), Yan (`arXiv:2505.06581`), and Alon–Moran–Schefler–Yehudayoff (COLT 2024, `arXiv:2304.03996`), avoiding unverified verbatim titles or initials for recent preprints.
