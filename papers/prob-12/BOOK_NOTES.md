# Book Edition Notes — DP Open Problem #12

**Artifacts created (strictly inside `prob-12/`):**
- `book_paper.tex` — *Proofs from THE BOOK* LaTeX source
- `book_paper.pdf` — Compiled 20-page PDF (8-page Main Body + 12-page Technical Appendix & References)
- `BOOK_NOTES.md` — This companion document

---

## 1. Two-Tier *Proofs from THE BOOK* Architecture

The edition preserves 1-to-1 theorem numbering with `paper.tex` and `REFEREE_FABLE_R2.md` while separating the luminous geometric and conceptual core from the heavy accounting and multilevel machinery:

### Main Body (Pages 1–8 — Target 5–8 Pages)
- **Section 1 (pp. 1–3): The Non-Smooth DP-SCO Complexity Landscape**
  - Concise problem setup, unified distillation of the structural obstructions at $\beta = \infty$, updated comparison table (**Table 1**), and a custom TikZ phase diagram (**Figure 1**) in the $(\log_n(1/\varepsilon), \log_n d)$ plane illustrating the universal $\varepsilon \le n^{-1/4}$ resolution, the Menart–Nikolov DP-SGD boundary $d \ge \varepsilon^4 n^2$, the private-proxy-oracle handoff $d = (\varepsilon n)^{4/3}$, and the narrowed open window.
- **Section 2 (pp. 2–5): Elementary Private-Proxy-Oracle Phased DP-AC-SA**
  - Conceptual diagnosis of the artificial $\Omega(1/\sqrt{\varepsilon})$ pure-RDP noise floor, clean statement of **Lemma 1** (BST14/BBG18+KOV15 vs. Pure RDP with sharpened constants $5, 16, 14$), the 3-line **Master Query Formula** $Q = \tilde{O}(\alpha^{-2} + \sigma_{\mathrm{floor}}\frac{\sqrt{d}}{\alpha}\sqrt{T(\alpha,d)})$, **Theorem 1** (with exact $\delta \in (0, 1/(2n))$ hypothesis), **Remark 1** (accurately scoped comparisons), and a crisp core proof.
- **Section 3 (pp. 5–6): Shaving $1/\varepsilon$ from ReSQue and Resolving All $\varepsilon \le n^{-1/4}$**
  - **Theorem 2** (under the global $\mathbb{R}^d$ convention of Carmon et al. Problem 2, explicitly scoped as a privacy-accounting and multilevel-estimator tightening), **Corollary 1** (3-line proof resolving all $d \ge 1$ in $\tilde{O}(n)$ queries whenever $\varepsilon \le n^{-1/4}$ and narrowing the open window to $\varepsilon \gg n^{-1/4},\, \sqrt{n} \ll d \ll \varepsilon^4 n^2$), and the four core architectural ideas behind Theorem 2.
- **Section 4 (pp. 6–8): The Book Gem — Sharp $d=1$ vs.\ $d=2$ Stability Phase Transition**
  - **Theorem 3** paired with a 2-panel geometric TikZ diagram (**Figure 2**) and its **complete, self-contained Book proof** right in the main body: exact $|T_\eta(x)-T_\eta(x')| \le \max(|x-x'|, 2\eta L)$ stability in $d=1$ ($\le n$ queries, zero smoothing, zero logs) versus the explicit rotated-$L|\langle u_t, w\rangle|$ zig-zag $\Theta(\eta L\sqrt{T})$ breakdown already at $d=2$ (contrasted with universal $2\eta L$ proximal stability), closing with the Open Frontier summary.

### Appendix (Pages 9–20 — Full Technical Verification)
- **Appendix A (pp. 9–11):** Complete proof of **Lemma 1(1)–(2)** with sharpened verified constants ($5$ in Part 1; $16, 8, 14$ in Part 2).
- **Appendix B (pp. 11–13):** Full pseudocode of **Algorithm 1** (Phased DP-AC-SA with full-batch switch and domain shrinking) and complete 5-step phase bookkeeping for **Theorem 1**.
- **Appendix C (pp. 13–18):** Complete multilevel proximal proof of **Theorem 2** — explicit inventory of cited Carmon et al. results, **Lemma 2** (unified subsampled + multi-epoch $(\varepsilon_{\mathrm{call}}, \delta_{\mathrm{call}})$-DP with constant $3456$), **Lemma 3** (extended $2^{j_{\max}} = \Theta(K)$ multilevel proximal estimator with constant $32 C_{\mathrm{sc}}$), **Algorithm 2** (parameterized by current center $x_{\mathrm{init}}$ and radius $R_{\mathrm{cur}}$), and full 5-step proof with the $\ln^{3.5}(n/\delta)\ln\ln(e^2 n)$ additive Chernoff tightening.
- **Appendix D (pp. 18–19):** Complete proof of **Proposition 4** (unavoidable $\Omega(1/\sqrt{\ln(2/q)})$ Poisson-subsampling noise floor) and **Remark 2** (uniform-batch $\tilde{\Omega}(n^{5/4})$ template observation and variable-batch counterexample).

---

## 2. Complete Checklist of `REFEREE_FABLE_R2.md` Fixes

Every mandatory item (`M1`–`M7`) and every secondary audit note from `REFEREE_FABLE_R2.md` has been folded into `book_paper.tex`:

| Item | Description from `REFEREE_FABLE_R2.md` | Resolution in `book_paper.tex` |
|---|---|---|
| **M1** | Scope Theorem 1's private-proxy-oracle win to $d < \min(n, (\varepsilon n)^{4/3})$ (not all $d < n$ when $\varepsilon < n^{-1/4}$). | Fixed in Abstract, Table 1, Figure 1 caption, and Remark 1; explicitly notes Menart–Nikolov DP-SGD beats Theorem 1 for $d > (\varepsilon n)^{4/3}$ and is optimal there. Also notes the boundary tie with KLL21 at $d=1, \varepsilon \asymp n^{-1/2}$. |
| **M2** | Add small-$\varepsilon$ corollary ($\tilde{O}(n)$ queries for all $d$ when $\varepsilon \le n^{-1/4}$) and narrow the open window to $\varepsilon \gg n^{-1/4},\, \sqrt{n} \ll d \ll \varepsilon^4 n^2$. | Added **Corollary 1** with explicit proof in Section 3, highlighted in Abstract, Table 1, and visualized directly in **Figure 1**. |
| **M3** | Count up to $L_{\mathrm{ls}} = C_{\mathrm{ls}}\ln(R_{\mathrm{cur}}\kappa/r)$ line-search calls per outer iteration, set $\zeta = 1/(10\kappa M_{\mathrm{out}} L_{\mathrm{ls}})$, and update $M_{\mathrm{tot}} = O(K\ln^3(n/\delta))$. | Applied in Algorithm 2, Step 1, Step 3, and Step 4 of Appendix C. Verified that $\sum_{\mathcal{O}_{\mathrm{ls}}}\varepsilon_m^2 = O(\frac{\ln^5(n/\delta)}{n^2}(\kappa^2 d + \frac{\beta^2\kappa^4}{K}))$ remains strictly dominated by $\mathcal{O}_{\mathrm{pg}}$ and $Q_{\mathrm{ERM}} = O(K T_3 \ln^3(n/\delta))$ holds unchanged (using $\ln\kappa\cdot T_1 = O(T_3)$). |
| **M4** | Abort to the *current center* $x_{\mathrm{init}}$ (previous private iterate), not $0$, on $\kappa < 2$, $\mathcal{G}^c$, and line-search failure. | Algorithm 2 parameterized by $(x_{\mathrm{init}}, R_{\mathrm{cur}})$ and returns $x_{\mathrm{init}}$ on every abort path; Step 5 explicitly verifies the restart abort error scales as $O(L R^{(s)}/\kappa)$ using $F_{\mathrm{reg}}(x^{(s-1)}) - F_{\mathrm{reg}}(\hat{w}^*) \le 3L R^{(s)}$. |
| **M5** | Theorem 2 domain assumption: ReSQue queries unbounded Gaussian perturbations $\bar{x} + \xi$, so assume $f(\cdot; z)$ is convex and $L$-Lipschitz on all of $\mathbb{R}^d$ (Problem 2 of Carmon et al.). | Explicitly assumed in Theorem 2 (dropping the unjustified bounded-domain-only alternative). |
| **M6** | Two constants in Lemmas 2A–2B: replace `1728` with `3456` in Lemma 2 (Algorithm 2-reg), and fix `6 C_sc` / `16 C_sc` to `12 C_sc` / `32 C_sc` in Lemma 3. | Both updated everywhere (Lemma 2 statement/proof, Theorem 2 Step 3(i), Lemma 3 statement/proof with explicit 3-line variance derivation, and Theorem 2 Step 1 variance check). |
| **M7** | Replace "self-contained, gap-free" for Theorem 2 with an honest list of cited Carmon et al. results. | Added dedicated **"Cited Ingredients from Carmon et al."** box at the start of Appendix C listing Lemma 5, Corollary 2, Lemma 6, Corollary 1, Proposition 2, Proposition 8, Theorem 3 utility calculations, and Corollary 3 (noting Corollary 3 is sketched there). |
| **Audit: Lemma 1(2)** | Fix Mironov (2017) weak triangle inequality citation from Proposition 2 to **Proposition 11**, and caveat reliance on MTZ19 Theorem 5 & Mironov Proposition 3. | Fixed to `\cite[Proposition~11]{Mironov17}` and explicitly noted all three cited facts at the start of Appendix A. |
| **Audit: Theorem 1** | Repeat $\delta \in (0, 1/(2n))$ hypothesis in Theorem 1 for exact minimax risk in Part 1. | Added $\delta \in (0, 1/(2n))$ directly to Theorem 1's statement and Step 4. |
| **Audit: Theorem 3** | Set $\epsilon' = \epsilon/3$ from the start and align index of $u_t$ between statement ($f_t$ uses $u_t$) and proof ($f_{t+1}$ uses $u_{t+1}$). | Applied cleanly: $w_{t+1} \perp v_t$, $u_{t+1} = (w_{t+1} + \tau\hat{v}_t)/\sqrt{1+\tau^2}$, $f_{t+1}(w) = L|\langle u_{t+1}, w\rangle|$. |
| **Audit: Table 1** | Note Menart–Nikolov Theorem 2 is stated for ERM with SCO via their reduction. | Added `(ERM+SCO red.)` to the MN25 Thm. 2 row in Table 1. |

---

## 3. Build & Quality Verification

- Compiled with `/opt/homebrew/bin/tectonic book_paper.tex` — **exit code 0**, **0 undefined references/citations**, **0 overfull/underfull hbox warnings** in `book_paper.tex` on the converged pass.
- Visually inspected all rendered pages of `book_paper.pdf` (Main Body: **8 pages**, Appendix + References: **12 pages**, total **20 pages**), confirming clean pagination, legible tables, and collision-free TikZ figures.
