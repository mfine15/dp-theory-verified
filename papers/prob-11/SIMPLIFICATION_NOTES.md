# Simplification & Tightening Notes (`paper.tex` / `paper.pdf`)

This note summarizes all mathematical tightenings, proof simplifications, minor edge-case repairs, and typesetting refinements applied when producing the publication-ready manuscript [paper.tex](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-11/paper.tex) and compiled PDF [paper.pdf](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-11/paper.pdf) from `SOLUTION.md` and `REVISION_NOTES.md`.

---

## 1. Compilation Summary

- **Compiler:** `/opt/homebrew/bin/tectonic paper.tex`
- **Status:** Exit code `0`; **zero** undefined references, **zero** undefined citations, **zero** `Overfull \hbox` or `Underfull \hbox` warnings on the final pass.
- **Compiled page count:** **19 pages** (`paper.pdf`, ~223 KiB, 11pt `article` with 1-inch margins, full self-contained proofs of Theorems 1–7, Table 1, and bibliography).

---

## 2. Major Analytic Constant Tightenings (Theorem 6A & 6B)

We tightened every multiplicative factor in the proof of Theorem 6A (and Theorem 6B) while simultaneously **shortening** the proof and extending its validity from $T \ge 4$ to **all $T \ge 2$**:

| Component | `SOLUTION.md` | `paper.tex` ($T \ge 2$) | `paper.tex` ($T \ge 4$) | Mechanism |
| :--- | :---: | :---: | :---: | :--- |
| **Step 1 lower bound** ($\gamma_F(A_T) / H_a \ge \cdot$) | $\frac{1}{1+3\pi} \approx 0.0959$ (factor $10.425$) | $\frac{1}{\sqrt{1+\pi^2}} \approx 0.3033$ (factor $3.297$) | $\frac{1}{\sqrt{1+\pi^2}} \approx 0.3033$ (factor $3.297$) | Single skew-symmetric Hilbert dual witness $Z = I_T + W$ ($\|Z\|_{\mathrm{op}} \le \sqrt{1+\pi^2}$) + exact 2-line Abel summation identity $1 + H_m - \frac{m}{T} - H_{m+1} = \frac{m(T-1-m)}{(m+1)T} \ge 0$ (valid for all $T \ge 1$; within $5\%$ of the sharp prefix-sum asymptotic constant $1/\pi$). |
| **Step 2 kernel envelope** ($C_0$) | $\frac{4\pi\sqrt{2}}{\sqrt{3}} \approx 10.260$ | $2\sqrt{2}\sqrt{1 + \frac{1}{2(23/24)^2}} < 3.516$ | $2\sqrt{2}\sqrt{1 + \frac{1}{3(95/96)^2}} < 3.275$ | Direct cancellation of $4\gamma\sin^2(\theta/2)$ in $|1 - \gamma e^{i\theta}|^2 / |1 - \lambda e^{i\theta}|^2 \le 1 + \frac{\delta^2}{4\gamma\sin^2(\theta/2)}$ at branch threshold $|\theta| = 2\delta$ (eliminates the $\pi^2$ loss). |
| **Step 2 integral factor** ($C_{\mathrm{int}}$) | $4.000$ | $\frac{2}{3} + \frac{1}{3(1-e^{-1})} < 1.195$ | $\frac{2}{3} + \frac{1}{3(1-e^{-1})} < 1.195$ | Parseval identity $\frac{1}{2\pi}\int_{-\pi}^\pi |1-re^{i\theta}|^{-1}\,d\theta = \sum_{k=0}^\infty c_k^2 r^{2k}$ with one-line inductive bound $c_k^2 \le \frac{1}{3k+1}$ (since $(2k+2)^2(3k+1)-(2k+1)^2(3k+4) = k \ge 0$) and $\frac{1}{3k+1} \le \frac{1}{3}(\frac{1}{2k}+\frac{1}{2k+1})$. Replaces split-domain integral estimation. |
| **Step 4 discretization & Thm. 5 ratio** | $\kappa^2 = (1 - \sqrt{2}/3)^{-2} \approx 3.579$ | $\frac{1+\varepsilon}{1-\varepsilon} < 1.731$ ($\varepsilon = \sqrt{2}(2^{1/4}-1)$) | $\frac{1+\varepsilon}{1-\varepsilon} < 1.731$ | (i) Asymmetric spectral bounds $\kappa_{\mathrm{lo}} M^{1/2} \le |L| \le \kappa_{\mathrm{up}} M^{1/2}$ in Theorem 5 (factor $\kappa_{\mathrm{up}}/\kappa_{\mathrm{lo}}$ instead of $\kappa^2$); (ii) clipped **geometric-dyadic** half-open partition $t_m = 1 - 2^{-m/2}$, $J_j = (t_{j-1}, \min(t_j, 1-1/T)]$ with geometric midpoints $\lambda_j = 1 - \sqrt{(1-a_j)(1-b_j)} \in (0, 1-1/T)$ strictly (same pole count $s \le 2\lceil\log_2 T\rceil$, dropping per-pole error from $1/3$ to $2^{1/4}-1 \approx 0.1892$, and avoiding boundary double-counting if $\nu$ has atoms at breakpoints). |
| **Combined $C''$** (Thms. 6A & 6B vs. $H_a$) | $\approx 147 \le \mathbf{150}$ | $< 7.27 \le \mathbf{8}$ (**$\sim 20\times$ tighter**) | $< 6.77 \le \mathbf{7}$ (**$\sim 22\times$ tighter**) | Product $C_{\mathrm{int}} C_0 \frac{1+\varepsilon}{1-\varepsilon}$. |
| **Combined $C'$** (Thm. 6A vs. $\gamma_F \le \gamma_2$) | $\approx 1532 \le \mathbf{1600}$ | $< 23.95 \le \mathbf{24}$ (**$\sim 64\times$ tighter**) | $< 22.32 \le \mathbf{23}$ (**$\sim 69\times$ tighter**) | Product $\sqrt{1+\pi^2}\, C''$. |

---

## 3. Additional Mathematical Tightenings & Self-Contained Polish

1. **Theorem 3B(1) — Exact closed-form upper bound on $A_{\mathrm{block}}^{(r)}$ (removing $+ O(B^{1/4})$):**
   - Using the Schur–Horn theorem to guarantee a real rank-$s$ orthogonal projection $P = Q^\top Q \in \R^{r\times r}$ with constant diagonal $P_{c,c} = s/r$ for all $0 \le s \le r$, and balancing the two channel groups with scaling $b^{1/4}$ ($b := (1-s/r)B$), every active row of $L$ and column of $R$ has squared $\ell_2$-norm $\frac{s}{r} + \sqrt{(1-s/r)B}$, yielding the exact closed-form bound
     $$\gamma_2^{(s)}(A_{\mathrm{block}}^{(r)}) \;\le\; \sqrt{\left(1 - \frac{s}{r}\right)B} + \frac{s}{r}$$
     (tightening the previous $\sqrt{(1-s/r)B} + O(B^{1/4})$ and matching $s=0$ and $s=r$ exactly).
2. **Theorem 3B(2) — Exact threshold repair for $A_{\mathrm{univ}}$ ($T \ge 64$ instead of $T \ge 32$):**
   - Noted that at $T = 32$, $\frac{T}{4\log_2 T} = \frac{32}{20} = 1.6 < 2$ gives $K = \lfloor \log_2 1.6\rfloor = 0$ (the exact threshold for $K \ge 1$ is $T \ge 44$). Stated Theorem 3B(2) cleanly for all integers $T \ge 64$, where $T/(4\log_2 T) \ge 8/3 > 2$ guarantees $K \ge 1$, $B_m \ge 2$, and $\sum_{m=1}^K T'_m \le T$.
3. **Theorem 4A — Explicitly noted unconstrained complementary factor:**
   - The proof of Part A does not require the complementary factor ($R$ when $L$ is $b$-banded, or $L$ when $R$ is $b$-banded) to be lower-triangular; this is now stated explicitly.
4. **Theorem 4B(1) — Self-contained derivation of the singular values of $U_n$:**
   - Added the 2-line derivation via $(U_n U_n^\top)^{-1} = B_n^\top B_n$ with explicit orthogonal eigenvectors $v_k^{(m)} = \sin\!\left(\frac{(n+1-k)(2m-1)\pi}{2n+1}\right)$ and eigenvalues $4\sin^2\!\left(\frac{(2m-1)\pi}{2(2n+1)}\right)$.
5. **Theorem 7 — Simultaneous per-step combined state $s_t(L) + s_t(R) \le q\lceil\log_2 T\rceil$:**
   - Observed that at every cut $k \in \{1, \dots, T-1\}$ and every HODLR level $\ell$, the unique straddling block $B_{\ell,m}$ uses state in *either* $R$ (if $k < t_{\ell,m}$) *or* $L$ (if $k \ge t_{\ell,m}$), never both. Thus the simultaneous combined end-to-end state satisfies $s_{k+1}(L) + s_{k+1}(R) \le q\lceil\log_2 T\rceil$ at every step (half of the naive $2q\lceil\log_2 T\rceil$ sum). Also explicitly addressed zero-padding boundary channels ($t_{\ell,m} \ge T$ correspond to zero blocks) and the non-degeneracy of $K_Y$ in the John-ellipsoid lemma.
6. **Theorem 1 — Explicit $r_k = 0$ convention:**
   - Clarified the empty-factor / $F_{k+1} = 0$ convention when $r_k = 0$ so the left-inverse step is completely formal.
7. **Exposition & Bibliography:**
   - Removed all internal scratchpad, verdict, referee-response, and `verify.py` meta-talk.
   - Consolidated duplicate bibliographic entries (`arXiv:2405.15913` and McKenna 2024 are the same paper) and completed full bibliographic metadata for Pillutla et al. (`arXiv:2506.08201`), Kalinin–Lampert (NeurIPS 2024), Dvijotham et al. (`arXiv:2404.16706`), Henzinger–Upadhyay–Upadhyay (`arXiv:2307.08970`), and Andersson–Yehudayoff (`arXiv:2505.00181`).
   - Preserved every scope boundary and repaired claim from `REVISION_NOTES.md`: low-state workloads ($s(A) = O(\mathrm{polylog}\,T)$) open, sharp asymptotic constant $\frac{1}{\pi}\ln T + O(1)$ open, increasing workloads (cumulative DP-SGD momentum and $\alpha > 1$ fractional integration) excluded from Theorem 6A, sliding-window end-to-end vs. noise-correlator state explicitly separated, Vandermonde non-optimality caveat in Theorem 6B, and linear/continuous vs. cryptographic sampler model boundary.
