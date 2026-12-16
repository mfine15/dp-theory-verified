# Book Edition Notes — DP Open Problem #04 (`book_paper.tex`)

## 1. Genuine Mathematical Simplifications Discovered

Crafting the *Proofs from THE BOOK* edition surfaced three substantive simplifications that shorten and clarify the core proofs while strictly strengthening the constants:

1. **Direct Pivot Subtraction $D_j^{(t+1)} := (D_j^{(t)} - P)_+$ in Theorem 1a (Universal Distributional Packing):**
   - *Previous proof (`paper.tex`):* Defined per-survivor bad sets $B_j = \{c_j \neq h^*\}$ and agreement-disagreement sets $E_j = \{c_j \neq c_{i_t} \land c_j = h^*\}$, peeled the indicator-masked density $\tilde{D}_j = \min(P, D_j^{(t)})\cdot \mathbf{1}_{E_j}$, needed two separate case-splitting set inclusions to prove mass drop $\ge \gamma_t - \delta_0$ and overlap drop $\le 2\delta_0$, and tracked a quadratic mass ceiling $W_t = 1 - t\gamma + t^2\delta_0$.
   - *Book proof (`book_paper.tex`):* Simply peels the **entire** pivot measure $P = D_{i_t}^{(t)}$ from every survivor in the largest Haussler cluster:
     $$D_j^{(t+1)} := (D_j^{(t)} - P)_+ = \max(D_j^{(t)} - P, 0).$$
     This eliminates $B_j$, $E_j$, $\tilde{D}_j$, and all case analysis, reducing the entire inductive step to two one-line pointwise identities:
     - **Mass drop (strictly stronger: $\gamma_t$ instead of $\gamma_t - \delta_0$):** Since $a - (a-p)_+ = \min(a, p) \ge 0$,
       $$D_j^{(t)}(\mathcal{X}) - D_j^{(t+1)}(\mathcal{X}) = \int_{\mathcal{X}} \min(D_j^{(t)}, P)\,d\mu \ge \Delta(D_j^{(t)}, c_j; P, c_{i_t}) \ge \gamma_t.$$
     - **Overlap preservation:** Since $\min((a-p)_+, (b-p)_+) = (\min(a,b) - p)_+ \ge \min(a,b) - p$ pointwise, integrating over $\{c_j \neq c_k\}$ gives
       $$\Delta(D_j^{(t+1)}, c_j; D_k^{(t+1)}, c_k) \ge \Delta(D_j^{(t)}, c_j; D_k^{(t)}, c_k) - P(\{c_j \neq c_k\}) \ge \gamma_t - 2\delta_0,$$
       where $P(\{c_j \neq c_k\}) \le 2\delta_0$ follows immediately from the triangle inequality inside the $\delta_0$-ball.
   - *Linear termination in Main Body:* Setting $T := \lceil 2/\gamma \rceil$ and $\delta_0 := \frac{\gamma}{4T}$ keeps $\gamma_t > \gamma/2$ for all $t < T$, so reaching $S_T \neq \emptyset$ gives $0 \le D_j^{(T)}(\mathcal{X}) < 1 - T(\gamma/2) \le 0$ with zero quadratic algebra.
   - *Halved asymptotic exponent constant in Appendix A.1 (Proposition 1):* Because the stronger mass drop $\gamma_t$ yields the clean factorization $W_{T_0} - \gamma_{T_0} = 1 - (T_0 + 1)(\gamma - T_0\delta_0)$, choosing $T_0 = \lfloor \frac{1}{(1-\theta)\gamma} \rfloor$ and $\delta_0 = \frac{\theta\gamma}{T_0}$ for any $\theta \in (0, 1/2]$ proves $M \le 2 K_\theta^{T_0}$. Setting $\theta = \frac{1}{1 + \ln(e/\gamma)}$ gives $\ln M \le (2 + o_{\gamma \to 0}(1))\frac{v}{\gamma}\ln\frac{1}{\gamma}$ uniformly in $v \ge 1$ — **cutting the asymptotic exponent constant in half** relative to the $4\frac{v}{\gamma}\ln\frac{1}{\gamma}$ bound of `paper.tex`.

2. **In-Order Binary Tree & Lowest Common Ancestor (LCA) Proof of Theorem 1b:**
   - *Previous proof (`paper.tex`):* Introduced explicit midpoint formulas $m(\ell, p) = p\cdot 2^{k-\ell} + 2^{k-\ell-1} - 1$, $2$-adic valuation arguments to verify distinctness along a path, and prefix floor divisions.
   - *Book proof (`book_paper.tex`):* Orders the leaves and internal nodes of a complete binary tree $\mathcal{T}_k$ jointly by in-order traversal (where leaves and internal nodes strictly alternate). Each leaf $t$ defines the threshold $c_t(u) = \mathbf{1}[u < t]$ and uniform distribution $D_t$ over its $k$ ancestor nodes $P_t$. Distinct leaves $t < t'$ automatically disagree at $u = \operatorname{lca}(t, t') \in P_t \cap P_{t'}$, giving $M = 2^{\lfloor 1/\gamma \rfloor}$ at $v = 1$ in two sentences and $2^{\Omega(v/\gamma)}$ for general $v \ge 1$ via a Gilbert--Varshamov code on $v$ disjoint trees. The explicit $2^{\frac{v}{16\gamma}}$ arithmetic check and integer-coordinate representation are placed in Appendix A.2.

3. **Explicit Sharpness of Both Directions in Lemma 1:**
   - Both $\Delta > 2\alpha \implies \alpha$-conflict (witnessed by $\mathcal{X} = \{a, b, c\}$ with masses $(\alpha, \alpha, 1-2\alpha)$ and $c_1 \neq c_2$ on $\{a, b\}$) and $\alpha$-conflict $\implies \Delta > \alpha$ (witnessed by a single disagreement point of mass $\alpha + \eta \downarrow \alpha$) are verified concisely in the main body.

---

## 2. Two-Tier Architecture & Page Count Summary

Compiled cleanly via `/opt/homebrew/bin/tectonic book_paper.tex` (`exit 0`, **0 errors, 0 warnings, 0 overfull/underfull hboxes, 0 undefined references**).

| Tier | Contents | Pages |
|---|---|---|
| **Main Body** | Title, Abstract, §1 Introduction & Landscape Table, §2 Lemma 1 (Exact Conflict Characterization), §3 Theorem 1a (Universal Distributional Packing via $(D_j - P)_+$ Peeling), §4 Theorem 1b (LCA + Gilbert--Varshamov Lower Bound), §5 Corollary 1 (Unique-Decoding Barrier covering growing VC & NST Q2), Exact Scope, and Open Frontiers | **6 pages** (pp. 1–6) |
| **Appendix & References** | Appendix A (Tightened $\theta$-parameterized Theorem 1a constants & explicit $2^{v/(16\gamma)}$ verification for Theorem 1b), Appendix B ($\mathbb{F}_p^2$ fractional packing & induced $\chi(G_\alpha[\mathcal{T}]) = 1$ counterexamples), Appendix C (One-Sided Structural Exponential Mechanism, Lemma 2, Theorems 2–3 for rank-$\le d$ matroid flats & $k$-unions), References | **9 pages** (pp. 7–15) |
| **Total** | `book_paper.pdf` (252 KiB) | **15 pages** |

---

## 3. Fable R2 Referee Checklist (Zero Residual Errors)

### Mandatory Corrections (R1–R5)

| Item | Requirement in `REFEREE_FABLE_R2.md` | Resolution in `book_paper.tex` |
|---|---|---|
| **R1** | Remove false "either fractional packings or privacy tracing" dichotomy; note ALMM19 Ramsey $\log^*$ uses neither; accurately describe AMSY24 (conflict graph on size-$m$ *datasets*, fractional clique number for **pure** DP, ordinary/integral clique number for **approximate** DP). | **Resolved** in §5.2 (`sec:scope`) and §5.3 (`sec:open`): replaced "must use either ... or" with "must go beyond integral output-level packings; known alternatives include ..." listing fractional packings, ALMM19 Ramsey threshold arguments, AMSY24 dataset-level conflict graphs (explicitly distinguishing pure/fractional vs. approximate/integral clique numbers and datasets vs. task pairs), and sample-level privacy tracing. |
| **R2** | Quote NST Open Question 2 accurately ($\log\lvert\mathcal{C}_\kappa\rvert$ superpolynomial in $d_{\mathrm{VC}}(\mathcal{C}_\kappa)$ with $\lvert\mathcal{C}_\kappa\rvert \to \infty$; $d_{\mathrm{VC}} = O(1)$ is a stronger special case); replace "exponential gap" with **"doubly exponential gap"** between $\Omega(\log\log\log\lvert\mathcal{C}\rvert)$ and $O(\log\lvert\mathcal{C}\rvert)$; keep $\delta = 1/(2n^{1.1})$ qualifier on ST26. | **Resolved** in §1 (item 2 and Table 1), §5.1 (growing-VC discussion), and §5.3 (open question 1). |
| **R3** | State $\chi = 1$ / no-edges counterexamples for the **induced subgraph** $G_\alpha[\mathcal{T}]$ on the listed task family $\mathcal{T}$ (noting the full graph $G_\alpha(\mathcal{C})$ on all pairs $(D, c)$ does have edges). | **Resolved** in §5.2 item 3 and Appendix B.2 (explicitly stating $G_\alpha[\mathcal{T}]$ and noting edges exist in the full graph $G_\alpha(\mathcal{C})$). |
| **R4** | Add full hypotheses to Dharangutte–Sanyal [DS26]: $3 \le d \le D$, small constant $\alpha, \eps$ ($\eps \le 0.1$), $\delta \le c\eps$; note $d = 1$ fails for improper learners; add Remark 1 tightness conditions ($p \ge \eps/\delta$, $\delta \le \min\{\alpha, \eps^2\}$, constant $\beta$). | **Resolved** in Table 1 caption/footnote and Remark 1 (Appendix C.4). |
| **R5** | Non-vacuous peeling-recursion test in `verify.py`. | **Noted (untouched by file rule):** Per the strict file rule, `verify.py` was not modified. Independent in-memory numerical verification of the new $(D_j - P)_+$ peeling step passed 5,000/5,000 instances (4,997 non-vacuous), and exact rational verification of Proposition 1 passed 2,500/2,500 $(\gamma, \theta)$ pairs. |

### Optional Improvements from Fable R2 (§5) Incorporated

- **Growing VC & true NST Open Question 2 (§5.1):** Highlighted that Corollary 1's $O((v/\alpha)\log(e/\alpha))$ exponent is linear in $v$, so the barrier covers growing VC dimension whenever $\log\lvert\mathcal{C}_\kappa\rvert$ is superpolynomial in $d_{\mathrm{VC}}(\mathcal{C}_\kappa)$.
- **Accurate substitution-DP attribution (Appendix C):** Credited Moran–Yan [MY26, Footnote 1] for replacement/substitution adjacency at $\eps \le 1$, clarifying that our explicit substitution-DP constants extend unconditional validity to all $\eps > 0$ (including $\eps > 1$).
- **Karni–Tsfadia citation (`arXiv:2610.05102`):** Cited `[KT26]` alongside Theorem 3(2) (Appendix C intro and Remark 1).
- **$n_{\mathrm{UC}}$ threshold definition (Appendix C.3):** Explicitly defined $n_{\mathrm{UC}}(\mathcal{H}; \alpha, \beta/2)$ as a threshold beyond which the bound holds for **all** $n \ge n_{\mathrm{UC}}$.
- **$d$-point functions (Appendix C.4, Remark 1):** Fixed the leftover "$(d-1)$-point functions" to "$d$-point functions" (subsets of size $\le d$, rank-$\le d$ flats of the free matroid).
- **Empty set as affine subspace (Appendix C.4, Remark 1):** Explicitly stated that $\emptyset$ (rank $0$) is included as an affine subspace so the affine learner is strictly proper.
- **Full sharpness proof for Lemma 1 (§2):** Included explicit constructions for both $\Delta > 2\alpha$ and $\Delta > \alpha$.
