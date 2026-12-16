# Simplification, Tightening, and Typesetting Notes (`paper.tex` / `paper.pdf`)

This note documents all mathematical tightenings, proof simplifications, edge-case repairs, and typesetting choices made in producing the self-contained, publication-ready LaTeX manuscript [`paper.tex`](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-10/paper.tex) and compiled PDF [`paper.pdf`](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-10/paper.pdf) from [`SOLUTION.md`](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-10/SOLUTION.md) and [`REVISION_NOTES.md`](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-10/REVISION_NOTES.md).

---

## Build & Compilation Summary

- **Compiler:** `/opt/homebrew/bin/tectonic paper.tex` (Tectonic 0.16.9)
- **Exit status:** `0`
- **Compiled page count:** **19 pages** (`paper.pdf`, 220.5 KiB, US Letter, `11pt`, 1-inch margins)
- **Diagnostics on final pass:** **Zero** undefined references, **zero** undefined citations, **zero** overfull/underfull `\hbox` warnings, **zero** missing-character or font-substitution warnings.

---

## Mathematical Tightenings & Simplifications

### 1. Exact Binary Tree Logarithmic Exponent & Rebalanced Thresholds (Lemma 2.1, Theorem 1B, Theorem 3)
- **Corrected Binary Tree $\log T$ overcount:** In `SOLUTION.md`, the Gaussian Binary Tree prefix-sum noise standard deviation was stated as $\sigma\sqrt{L+1} = O(\frac{\sqrt{w}\,L\sqrt{\ln(1/\delta)}}{\eps})$ yet the union-bound error was written with $\log^{3/2}(T)\sqrt{\ln(T/\beta)}$ instead of $\log(T)\sqrt{\ln(T/\beta)}$ (double-counting a $\sqrt{\log T}$ factor). Lemma~2.1(2) now states and proves the exact Binary Tree error $O\!\big(\frac{B\sqrt{s}\log(N)\sqrt{\ln(1/\delta)\ln(N/\beta)}}{\eps}\big)$.
- **Theorem 1B sharpening:** Balancing the exact Binary Tree bound against $T/(w+1)$ at $w = \Theta\!\big((T\eps/(\log(T)\sqrt{\ln(1/\delta)\ln(T/\beta)}))^{2/3}\big)$ sharpens the worst-case bound to
  $$O\!\left(\frac{T^{1/3}\log^{2/3}(T)\ln^{1/3}(1/\delta)\ln^{1/3}(T/\beta)}{\eps^{2/3}}\right).$$
- **Theorem 3 (Two-Phase & $K$-Phase Barrier) — full $\log T$ improvement:**
  - In Part~1 ($K = 1$), rebalancing the public Phase-2 activity threshold from $w = \sqrt{T}$ to $w = \lceil \sqrt{T}/(L+1)\rceil$ balances the Binary Tree error $O(\sqrt{w}(L+1)\sqrt{\ln(1/\delta)\ln(T/\beta)}/\eps)$ against the threshold-array error $O(\sqrt{(T/w)\ln(1/\delta)\ln(T/\beta)}/\eps)$, shaving a **full $\log T$ factor** off `SOLUTION.md`'s bound—from $O(T^{1/4}\log^{3/2}(T)\sqrt{\ln(1/\delta)\ln(T/\beta)}/\eps)$ down to
    $$O\!\left(\frac{T^{1/4}\sqrt{\log(T)\ln(1/\delta)\ln(T/\beta)}}{\eps}\right).$$
  - In Part~2 ($K$ interleaved phases with collapsed private-phase increments), setting $w = \lceil \sqrt{TK}/(L_{\mathrm{comp}}+1)\rceil$ sharpens the bound to
    $$O\!\left(\frac{\big((TK)^{1/4}\sqrt{\log T} + \sqrt{K}\log T\big)\sqrt{\ln(1/\delta)\ln(T/\beta)}}{\eps}\right),$$
    matching the tightened $K=1$ bound and scaling as $O((TK)^{1/4}\sqrt{\log T\ln(1/\delta)\ln(T/\beta)}/\eps)$ throughout $K \le T/\log^2 T$.
  - Explicitly verified same-item replacement adjacency $(u^*,+1) \leftrightarrow (u^*,-1)$ ($c'_1(u^*) = c_1(u^*) \pm 2$) in the threshold-indicator $\ell_2$-sensitivity proof for both strict ($c > 0$, sensitivity $\le \sqrt{2}$) and general ($c \neq 0$, sensitivity $\le 2$) conventions.
  - Preserved all scope caveats verbatim (Phase-2 / public-query outputs only, obliviousness to internal randomness, and Remark~4.3 removing advance knowledge of $x^{(2)}$).

### 2. Sharper Tail Bound & Simplified Composition Parameter (Theorem 1C & Corollary 1C.1)
- **Zero polylogarithmic factor on the heavy-item count $N_t^{\mathrm{flip}}(w)$:** In the proof of Theorem~1C, when $j^* > j_0$ we obtain $\tau_{j^*} < 2\sqrt{2}\,N_t^{\mathrm{flip}}(w^*)$ with a pure constant multiplier. Making this explicit sharpens Theorem~1C from $\tO(W_t^{\mathrm{flip},*}(x) + 1/\eps)$ to
  $$|\hat{D}_t - D_t(x)| \;=\; O\!\left(\min_{w \ge 1}\!\left(C_{\mathrm{tree}}\frac{\sqrt{w}}{\eps} + N_t^{\mathrm{flip}}(w)\right) + \Delta_{\mathrm{svt}}\right),$$
  which also tightens the Corollary~1C.1 total-flippancy bound to $O(C_{\mathrm{tree}}^{2/3} K_t^{1/3}/\eps^{2/3} + \Delta_{\mathrm{svt}})$.
- **Simplified $\eps_{\mathrm{svt}}$:** Eliminated two redundant branches in `SOLUTION.md`'s 4-branch $\max/\min$ definition of $\eps_{\mathrm{svt}}$. Because $\eps \in (0,1]$ and $\delta \in (0,1/2)$ imply $\ln(2/\delta) > \ln 4 > 1$, the term $\frac{\eps}{4\sqrt{2J\ln(2/\delta)}}$ is strictly smaller than both $\sqrt{\eps/(8J)}$ and $1$; hence Lemma~2.1(4) proves that the simple two-branch formula
  $$\eps_{\mathrm{svt}} := \max\!\left(\frac{\eps}{2J},\; \frac{\eps}{4\sqrt{2J\ln(2/\delta)}}\right)$$
  suffices unconditionally.
- **Closed edge cases:** Explicitly noted that $w^* > w_J$ forces $j_0 = j^* = J$ (so $j^* > j_0$ always implies $w_{j^*-1} \ge w^*$), verified $T/w_J \le T^{1/3} \le \sqrt{w_J} < E_J$ explicitly, and wrote out the exact Laplace tail split ($|\rho_j| \le \Delta_{\mathrm{svt}}/3$, $|\nu_{j,t}| \le 2\Delta_{\mathrm{svt}}/3$).

### 3. Air-Tight Edge-Case Hardening & Exact Two-Way Equivalence (Theorem 4)
- **Exact two-way equivalence at $n_0 = \lceil T^{1/3}\rceil$ via $r$-bucket parallel composition:** `SOLUTION.md` stated "$o(T^{1/3})$ iff $o(n)$ at $n = T^{1/3}$", which has a subtle polylog gap if the oracle at $n_0 = T^{1/3}$ saves less than $\polylog(T)$ over $n_0$. We resolved this rigorously using $r = \lceil n/n_0\rceil$ disjoint slot buckets of size $\le n_0$ running independent copies of $\Pcore(n_0, 3T)$ (zero privacy loss by parallel composition, stream length $\le \min(n_0,n)w + T \le 3T$ per bucket), proving that arbitrary-universe turnstile count-distinct admits error $O(T^{1/3-\Omega(1)})$ **if and only if** the single core $\Pcore(\lceil T^{1/3}\rceil, T)$ admits error $O(n^{1-\Omega(1)})$ (and any $\omega(\log^2(T)\ln(1/\delta)\ln(T/\beta)/\eps^2)$ improvement at $n_0 = \lceil T^{1/3}\rceil$ transfers cleanly). The sharper quantitative exponent $\tO(T^{(\gamma+\eta)/(2\gamma+1)})$ for general $\Pcore(n, T')$ is retained intact.
- **Exact $3T$ stream length without rounding slack:** Defining $n := \lfloor 2T/w \rfloor$ (instead of $w = \lceil 2T/n \rceil$) ensures both $|H_{\mathrm{act}}(s)| \le n$ on $S_{\mathrm{good}}(x)$ and $nw + T \le 3T$ identically (eliminating an off-by-$n$ ceiling slack in $nw + T$).
- **Exact integer activation thresholds:** Restricting $w \in 8\Z_{\ge 2}$ makes $\frac{5}{8}w, \frac{3}{4}w, \frac{7}{8}w$ exact integers, so the stopping condition $m_t(u) + \nu_{u,t} \ge \frac{3}{4}w + \rho_u$ triggers cleanly at or before $m_t(u) = \frac{7}{8}w$ with zero rounding ambiguity.
- **Full signed-multiplicity adjacency verification & layer-cake justification:** Verified all three sign transitions ($k \leftrightarrow k+1$, $0 \leftrightarrow -1$, $-k \leftrightarrow -(k+1)$) preserve exact 1-event adjacency in the length-$w$ unary initialization block, added the 1-line layer-cake identity justifying $\E_{s \sim M_1(x)}[f(s)] \le e^{\eps/3}\E_{s \sim M_1(x')}[f(s)] + \delta_1$ in Step~4, and tightened Part~2's bias requirement from $\beta_1 \le T^{-1/4+\alpha/2}$ to the exact threshold $\beta_1 \le T^{-1/4 + 3\alpha/2}$ (with full $\eps$-dependence stated).

### 4. Exponential Sharpening & Complete Proofs (Theorem 5 & Remarks 6.1–6.2)
- **Theorem 5(2) sharpened via binomial Hamming-distance averaging:** Replaced the worst-case Hamming-diameter bound $1+f(w) \le e^{T\eps}$ with the exact binomial averaging bound
  $$1 \;=\; \sum_{w' \in \{-1,+1\}^T} p(w') \;\ge\; p(w)\sum_{d=0}^T \binom{T}{d} e^{-\eps d} \;=\; p(w)(1+e^{-\eps})^T \;\implies\; 1+f(w) \;\le\; \left(\frac{2}{1+e^{-\eps}}\right)^T \;\le\; e^{T\eps/2},$$
  tightening the unconditional Parity-Fourier inequality from $\frac{\sinh(\eps/2)e^{T\eps/2}}{\sqrt{T}}$ to
  $$\min_{t \in [T]} \big|\E[(-1)^{Z_t}]\big| \;\le\; \frac{\sinh(\eps/2)}{\sqrt{T}}\left(\frac{2}{1+e^{-\eps}}\right)^{T/2} \;\le\; \frac{\sinh(\eps/2)\,e^{T\eps/4}}{\sqrt{T}},$$
  halving the exponent in $T\eps$ and capping the exponential base at $\sqrt{2}$ for all $\eps > 0$ (e.g., at $\eps = 3, T = 6$, the bound tightens from $7043.8$ to $6.01$). All caveats (nontriviality restricted to $T\eps = O(1)$ and the explicit small-parity bounded-deconvolution counterexample) are preserved in Remark~6.1.
- **Self-contained proofs for Theorem 5(1) and 5(3):** Added the complete 5-line discrete-Helmholtz summation-by-parts proof of $\E[g(c+Z)] = \mathbf{1}[c > 0]$ (valid for all $c \in \Z$) and exact variance derivation $\Var(g(Z)) = \frac{q(1-q+q^2)}{(1-q)^3}$ in Part~1, and the exact closed-form variance bound $\Var(\hat{p}_{t_k}) \le \frac{1}{2\eps^2\sinh^2(\eps/2)} + \frac{2}{\eps^2} + \frac{1}{4\sinh^2(\eps/2)} = O(1/\eps^4)$ in Part~3 (preserving the toy-family scope caveat).
- **Remark numbering:** The checkpointed $d$-level tree heuristic (`Remark 5.1` in `SOLUTION.md`) is cleanly numbered `Remark 6.2` in Section~6 alongside `Remark 6.1` (Scope Caveats for Theorem~5(2)–(3)).

---

## Structural & Typesetting Improvements

- **Consolidated DP primitives (Lemma 2.1):** Extracted the Laplace/Gaussian mechanisms, Gaussian Binary Tree Mechanism, `\textsf{AboveThreshold}`, and basic/advanced composition into a single self-contained preliminaries lemma, removing repeated boilerplate from Theorems~1A–4.
- **Publication-ready framing & honest attribution:** Stripped all internal scratchpad, verdict, audit, and `verify.py` meta-commentary; preserved complete attribution to JKRSS'23 (`\cite{JKRSS23}`), HSS'24 (`\cite{HSS24}`, including Theorem~7's output-determined barrier), and 2024–2026 follow-ups (`\cite{ACS26,AJS26,AHSS25,CEMMOZ25,RS24}`) in Section~1, Table~1, theorem headers, and `\begin{thebibliography}`.
- **Clean typography:** Removed redundant `inputenc` under XeTeX/Tectonic, replaced Unicode em-dashes with `---`, defined `\AT` via `\textsf{AboveThreshold}` to eliminate `lmodern` small-caps bold/italic font-substitution warnings, used ragged-right table columns and clean multi-line `align*` displays to eliminate all overfull/underfull boxes, and visually verified every page of `paper.pdf` (pulling a 2-line orphan reference cleanly onto page~19).
