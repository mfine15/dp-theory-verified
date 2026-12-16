# Open Problem #5: Combinatorial Characterization of Pure $\varepsilon$-DP PAC Learning & Proper vs. Improper Separation

**Verdict:** `NEW BARRIER / PARTIAL RESOLUTION` *(Part 2 — proper vs. improper pure-DP learning — is sharply resolved structurally by four new theorems with an exact leading-order double-logarithmic floor, complete infinite-class dichotomy, uniform $(2+o(1))$ proper derandomization, and exponential accuracy-threshold phase transition; Part 1 — a quantitative polynomial combinatorial characterization of improper pure-DP learning — remains open, with Alon–Moran–Schefler–Yehudayoff [COLT 2024] providing a qualitative graph-theoretic characterization via fractional clique dimension and our Section 2 proving unconditional barriers ruling out finite forbidden-submatrix, nested finite-family shattering, and first-order/local characterizations.)*

---

## Executive Summary

Pure $\varepsilon$-DP PAC learning of a concept class $\mathcal{C} \subseteq \{0,1\}^{\mathcal{X}}$ (at constant $\varepsilon = 1$, error $\alpha \in (0, 1/2)$, failure probability $\beta = 1/4$) is characterized up to constant factors by the **probabilistic representation dimension** $\mathrm{PRDim}(\mathcal{C})$ (Beimel–Nissim–Stemmer 2013/2019), which is equivalent to **public-coin one-way randomized communication complexity** $R^{1\text{-way}}(\mathrm{EVAL}_{\mathcal{C}})$ (Feldman–Xiao 2014/2015) and to a **single linear-programming fractional covering number** $\ln \mathrm{Cov}_\alpha(\mathcal{C}; \{0,1\}^{\mathcal{X}})$. Qualitatively, Alon–Moran–Schefler–Yehudayoff (COLT 2024) recently characterized pure-DP learnability via finiteness of a global graph-theoretic parameter, the **fractional clique dimension**, leaving quantitative equivalence to $\mathrm{PRDim}(\mathcal{C})$ open.

Open Problem #5 asks for:
1. A clean combinatorial dimension quantitatively (polynomially) equivalent to $\mathrm{PRDim}(\mathcal{C})$, and
2. The exact structural separation between **proper** ($h \in \mathcal{C}$) and **improper** ($h \in \{0,1\}^{\mathcal{X}}$) pure-DP PAC learning.

Our primary new contributions are **four sharp structural theorems resolving the proper vs. improper landscape** (Section 3), accompanied by **concise unconditional structural barriers** delineating what any combinatorial characterization of improper pure-DP learning must look like (Section 2).

### Summary of Main Results

#### A. Sharp Structural Resolution of Proper vs. Improper Pure-DP Learning (Section 3 — Primary New Results)
1. **Universal Dual-VC Lower Bound (Theorem 3.2) & Direct Parseval Dual-VC Bound (Lemma 3.2a):** For *every* concept class $\mathcal{C}$ with distinct concepts, effective domain $\mathcal{X}_{\mathrm{eff}}$, $d = \mathrm{VC}(\mathcal{C}) \ge 1$, $d^* = \mathrm{VC}(\mathcal{C}^*) \ge 1$, and *every* $\alpha \in (0, 1/2)$:
   $$\ln \mathrm{Cov}_{\alpha}^{\mathrm{prop}}(\mathcal{C}) \;\ge\; \frac{\ln |\mathcal{X}_{\mathrm{eff}}|}{d^*} - 4, \qquad \ln \mathrm{Cov}_{\alpha}^{\mathrm{prop}}(\mathcal{C}) \;\ge\; \frac{\ln |\mathcal{C}|}{d \cdot d^*} - 5.$$
   Thus *every* bounded-dual-VC class (points, thresholds, halfspaces, balls, boxes, projective planes) requires $\Omega(\log |\mathcal{X}_{\mathrm{eff}}|)$ proper pure-DP samples even when improper complexity is $O(1)$. Moreover, a direct Fourier/Parseval argument yields the exponential bound $d^* \le e^{k'}/(1-2\alpha)^2$ (where $k' = \ln \mathrm{Cov}_\alpha(\mathcal{C}; \mathcal{H})$), avoiding the exponential loss of Assouad's bound.
2. **Sharp Universal Double-Logarithmic Floor & Complete Infinite-Class Dichotomy (Theorem 3.3):** Combining Theorem 3.2 with Lemma 3.2a yields, for *every* concept class $\mathcal{C}$ with $|\mathcal{C}| \ge 3$ distinct concepts and *every* $\alpha \in (0, 1/2)$, a universal floor with **exact leading constant $1$**:
   $$\ln \mathrm{Cov}_{\alpha}^{\mathrm{prop}}(\mathcal{C}) \;\ge\; \ln\ln|\mathcal{C}| - 2\ln(\ln\ln|\mathcal{C}| + 5) - O_\alpha(1) \;=\; \ln\ln|\mathcal{C}| - 2\ln\ln\ln|\mathcal{C}| - O_\alpha(1),$$
   and $\ln \mathrm{Cov}_\alpha^{\mathrm{prop}}(\mathcal{C}) \ge \ln\ln|\mathcal{X}_{\mathrm{eff}}| - \ln(\ln\ln|\mathcal{X}_{\mathrm{eff}}| + 4) - 2\ln\frac{1}{1-2\alpha}$ for $|\mathcal{X}_{\mathrm{eff}}| \ge 3$. Consequently:
   - **Complete Infinite-Class Dichotomy:** A concept class $\mathcal{C}$ (countable or uncountable) is properly pure-DP PAC learnable (at any $\alpha < 1/2, \beta < 1, \varepsilon > 0$) **if and only if** $|\mathcal{C}| < \infty$.
   - **Information-Theoretic Caveat for Improper Infinite Learning (Bun–Nissim–Stemmer–Vadhan 2015, Theorem 7.2):** In contrast, improper pure-DP learning succeeds on infinite classes ($\mathrm{POINT}_{\mathbb{N}}$, $\binom{\mathbb{N}}{k}$, countably infinite forests/bounded-arboricity classes) **only information-theoretically when the learner may output from an uncountable hypothesis space** $\{0,1\}^{\mathbb{N}}$. By BNSV (2015, Theorem 7.2), no pure-DP learner (even improper) outputting from any *countable* hypothesis space — and hence no *algorithm* with finitely described outputs — can learn $\mathrm{POINT}_{\mathbb{N}}$.
   - **Leading-Order Sharpness:** The augmented point class $\mathcal{C}_N = \mathrm{POINT}_N \cup \mathcal{H}_1$ (Theorem 3.5) satisfies $\ln(|\mathcal{H}_1|-1) \le \ln\mathrm{Cov}_\alpha^{\mathrm{prop}}(\mathcal{C}_N) \le \mathrm{DRDim}_\alpha^{\mathrm{prop}}(\mathcal{C}_N) \le \ln|\mathcal{H}_1| = \ln\ln|\mathcal{C}_N| + O_\alpha(1)$, matching the universal floor to leading order (exact constant $1$, up to $2\ln\ln\ln|\mathcal{C}| + O_\alpha(1)$) and matching its own upper bound up to an additive $o(1)$.
3. **Full Derandomization of Proper Pure-DP with Uniform Factor $2 + o(1)$ (Theorem 3.4):** Unlike improper learning — where deterministic representation $\mathrm{DRDim}(\mathrm{POINT}_N) = \Theta(\log\log N)$ is unboundedly larger than $\mathrm{PRDim}(\mathrm{POINT}_N) = O(1)$ — for proper learning the universal $\ln\ln|\mathcal{C}|$ floor *completely absorbs* the Newman-style $+O(\log\log|\mathcal{C}|)$ derandomization overhead (cf. BNS 2019):
   $$\mathrm{DRDim}^{\mathrm{prop}}_{\alpha + \eta}(\mathcal{C}) \;\le\; \big(2 + o(1)\big) \ln \mathrm{Cov}_{\alpha}^{\mathrm{prop}}(\mathcal{C}) + O_\alpha\!\left(\ln\frac{1}{\eta}\right).$$
   Hence proper pure-DP is deterministically characterized (up to factor $2+o(1)$ and arbitrary $\eta > 0$ accuracy slack) by the $\ell_\infty$-convex-hull cover number $\min\{\ln|\mathcal{H}_0| : \mathcal{H}_0 \subseteq \mathcal{C},\; \mathcal{C} \subseteq \mathrm{conv}(\mathcal{H}_0) + [-(\alpha+\eta),\alpha+\eta]^{\mathcal{X}}\}$.
4. **Exponential Accuracy-Threshold Phase Transition (Theorem 3.5):** Quantitatively strengthening the qualitative observation of Beimel–Nissim–Stemmer (2019, §6.2) that accuracy boosting fails for restricted hypothesis spaces, for *every* pair $0 < \alpha_1 < \alpha_2 < 1/2$, there exists a family $\{\mathcal{C}_N\}$ with $|\mathcal{C}_N| = N + O_{\alpha_1,\alpha_2}(\log N)$ such that
   $$n_{\mathrm{pure}}^{\mathrm{prop}}(\mathcal{C}_N;\,\alpha_2) = \Theta_{\alpha_1,\alpha_2}(\log\log N) \qquad \text{while} \qquad n_{\mathrm{pure}}^{\mathrm{prop}}(\mathcal{C}_N;\,\alpha_1) = \Theta(\log N).$$
   Thus error amplification fails *exponentially* in proper pure-DP learning, and **no $\alpha$-independent dimension** can characterize proper pure-DP sample complexity up to polynomial factors across all constant $\alpha \in (0, 1/2)$.

#### B. Concise Structural Barriers for Improper Pure-DP Learning (Section 2)
1. **Complemented Forest & Arboricity Bound (Lemma 2.1; refining Esperet–Harms–Kupavskii 2022 & Harms–Wild–Zamaraev 2022):** Every bipartite forest $F$ — and every matrix obtained from a forest by arbitrary row/column complementations — satisfies $\mathrm{PRDim}_{1/4,1/4}(F) \le 11\ln 2 \approx 7.625$. More generally, every complemented bipartite graph of arboricity $a$ satisfies $\mathrm{PRDim}_{1/4,1/4}(G) \le (32a + \lceil\log_2(32a)\rceil + 1)\ln 2 = O(a)$ (recovering the EHK 2022 $O(a)$ adjacency-sketch bound with explicit constants and complementations; tight on $\binom{[N]}{a}$).
2. **High-Girth Expander Theorem (Theorem 2.2):** For every sufficiently large $N$, there exists $\mathcal{C}_N \subseteq \{0,1\}^N$ with $|\mathcal{C}_N| \ge N/2$ having **simultaneously growing girth** $g(\mathcal{C}_N) \ge 2\lfloor\sqrt{\log_2 N}\rfloor \to \infty$ and **growing improper pure-DP complexity** $\mathrm{PRDim}(\mathcal{C}_N) = \Omega(\sqrt{\log N}) \to \infty$ (with LPS Ramanujan graphs providing an explicit algebraic alternative, and $\mathrm{PG}(2,q)$ [girth 6, cf. Feldman–Xiao 2014/2015 on lines in $\mathbb{Z}_p^2$] and symplectic generalized quadrangles $W(q)$ [girth 8] providing small explicit witnesses).
3. **No Finite Forbidden-Submatrix or Nested Finite-Family Shattering Characterization (Theorem 2.3):** For any $k \ge 11\ln 2$, any finite bound $B \ge k$, and any finite family $\mathcal{F}$ of finite Boolean matrices, avoiding $\mathcal{F}$ (even up to permutations and arbitrary row/column complementations) cannot characterize $\mathrm{PRDim}_{1/4,1/4}(\mathcal{C}) \le k$ even up to $B$. More generally, no monotone shattering dimension defined by a nested sequence of *finite* families $\mathcal{W}_1, \mathcal{W}_2, \dots$ (literally covering $\mathrm{VC}$, $\mathrm{TD}$, and $\mathrm{LDim}$) can characterize $\mathrm{PRDim}(\mathcal{C})$ up to *any* unbounded functions. (This is fully consistent with AMSY 2024's fractional clique dimension, which is a *global* LP-type graph parameter.)
4. **Finite-vs.-Finite First-Order / Hanf Locality Barrier (Theorem 2.4):** For any quantifier rank $q$ and arbitrary target $B$, there exist **finite** bipartite graphs $F$ (a disjoint union of truncated $d$-regular trees) and $H = F \sqcup G_{N,d}$ (adding an LPS bipartite Ramanujan graph) that are $(3^q, t)$-Hanf-equivalent — hence indistinguishable by any first-order sentence of quantifier rank $\le q$ — yet $\mathrm{PRDim}_{1/4,1/4}(F) \le 11\ln 2$ while $\mathrm{PRDim}_{1/4,1/4}(H) > B$.
5. **Communication-Complexity Framing (Observation 2.5; Feldman–Xiao 2014/2015):** By Feldman–Xiao, a polynomial combinatorial characterization of $\mathrm{PRDim}(\mathcal{C})$ is strictly equivalent to a polynomial combinatorial characterization of $R^{1\text{-way}}(M)$ over all Boolean matrices $M$; even the qualitative $O(1)$ threshold $\{\mathcal{C} : \mathrm{PRDim}(\mathcal{C}) = O(1)\}$ is equivalent to characterizing the standard constant-cost randomized communication class $\mathrm{BPP}^0$ (since $\mathrm{BPP}^{0,1\text{-way}} = \mathrm{BPP}^0$).

---

## Before vs. After Comparison

| Aspect | Before (Prior State of the Art) | After (This Work) |
|---|---|---|
| **Proper vs. improper separation** | Known $O(1)$ vs. $\Theta(\log N)$ on $\mathrm{POINT}_N$ (BKN 2010, BNS 2013); Newman-style derandomization $\mathrm{DRepDim} = O(\mathrm{RepDim} + \ln d)$ and qualitative failure of accuracy boosting for restricted $\mathcal{H}$ (BNS 2019 §6.2); impossibility of learning $\mathrm{POINT}_{\mathbb{N}}$ with countable $\mathcal{H}$ (BNSV 2015, Thm. 7.2). | **Universal Dual-VC lower bound** $\Omega(\frac{\log|\mathcal{X}_{\mathrm{eff}}|}{\mathrm{VC}(\mathcal{C}^*)})$ (Thm. 3.2) & **direct Parseval dual-VC bound** $d^* \le e^{k'}/(1-2\alpha)^2$ (Lem. 3.2a); **sharp universal floor** $\ln\ln|\mathcal{C}| - 2\ln\ln\ln|\mathcal{C}| - O_\alpha(1)$ with exact leading constant $1$ (achieved up to additive $O_\alpha(1)$ by $\mathrm{POINT}_N \cup \mathcal{H}_1$); **complete infinite-class dichotomy** (proper pure-DP learnable $\iff |\mathcal{C}| < \infty$, contrasted with the strictly information-theoretic uncountable-$\mathcal{H}$ improper regime); **uniform $(2+o(1))$ proper derandomization** absorbing the $\log\log|\mathcal{C}|$ overhead (Thm. 3.4); **exponential accuracy-threshold phase transition** at every $0 < \alpha_1 < \alpha_2 < 1/2$ (Thm. 3.5). |
| **Characterization of improper pure-DP** | $\Theta(\mathrm{PRDim}(\mathcal{C})) = \Theta(R^{1\text{-way}}(\mathcal{C}))$ and $\mathrm{LDim} = 2$ vs. $\mathrm{PRDim} = \Theta(\log p)$ on lines in $\mathbb{Z}_p^2$ (Feldman–Xiao 2014/2015); $O(a)$ adjacency sketches for arboricity $a$ (EHK 2022, HWZ 2022); **qualitative** combinatorial characterization via finiteness of **fractional clique dimension** (Alon–Moran–Schefler–Yehudayoff, COLT 2024). | Explicit LP minimax collapse (Prop. 1.1) & consolidated failure table across 12 standard dimensions (adding girth-8 $W(q)$ and unbounded-girth expanders); **unconditional barriers** ruling out finite forbidden-submatrix, nested finite-family shattering (covering VC, TD, LDim), and finite-vs.-finite first-order/Hanf-local characterizations via complemented forests vs. high-girth expanders (Thms. 2.2–2.4), explaining *why* qualitative characterizations like AMSY (2024) and any quantitative characterization of $R^{1\text{-way}}(M)$ / $\mathrm{BPP}^0$ must be global and non-local. |
| **Remaining quantitative bottleneck (Part 1)** | Quantitative equivalence between AMSY's fractional clique dimension (or another combinatorial parameter) and $\mathrm{PRDim}(\mathcal{C})$ is open. | Pinpointed exact structural constraints: any quantitative combinatorial characterization of $\mathrm{PRDim}(\mathcal{C}) = \Theta(R^{1\text{-way}}(M))$ must be a *global*, non-local, asymmetric parameter that is invariant under column complementations and invariant up to an additive constant ($\pm \ln 2$) under row complementations. |

---

## 1. Preliminaries, Exact Equivalence Web, and Prior Literature

Let $\mathcal{C} \subseteq \{0,1\}^{\mathcal{X}}$ be a concept class with concept-instance matrix $M_{\mathcal{C}} \in \{0,1\}^{\mathcal{C}\times\mathcal{X}}$, $(M_{\mathcal{C}})_{c,x} = c(x)$. Without loss of generality, assume concepts in $\mathcal{C}$ are distinct; let $\mathcal{X}_{\mathrm{eff}}$ denote the equivalence classes of $\mathcal{X}$ under $x \sim x' \iff (\forall c\in\mathcal{C},\; c(x)=c(x'))$. For $\alpha \in (0, 1/2)$ and hypothesis space $\mathcal{H} \in \{\{0,1\}^{\mathcal{X}},\, \mathcal{C}\}$, define:
- **Probabilistic Representation Dimension** (Beimel–Nissim–Stemmer 2013/2019):
  $$\mathrm{PRDim}_{\alpha,\beta}(\mathcal{C}; \mathcal{H}) := \inf_{\mathcal{P} \in \Delta(2^{\mathcal{H}})} \left\{ \sup_{\mathcal{H}_0 \in \mathrm{supp}(\mathcal{P})} \ln |\mathcal{H}_0| \;:\; \forall c \in \mathcal{C},\; \forall D \in \Delta(\mathcal{X}),\; \Pr_{\mathcal{H}_0 \sim \mathcal{P}}\!\left[\exists h \in \mathcal{H}_0 : \mathrm{err}_{D,c}(h) \le \alpha\right] \ge 1 - \beta \right\}.$$
- **Fractional Covering Number (LP Value):**
  $$\mathrm{Cov}_{\alpha}(\mathcal{C}; \mathcal{H}) := \inf_{\mu \in \Delta(\mathcal{H})} \sup_{c \in \mathcal{C},\, D \in \Delta(\mathcal{X})} \frac{1}{\mu\big(B_\alpha(c, D; \mathcal{H})\big)}, \qquad B_\alpha(c, D; \mathcal{H}) := \{h \in \mathcal{H} : \mathrm{err}_{D,c}(h) \le \alpha\}.$$
- **Deterministic Representation Dimension:**
  $$\mathrm{DRDim}_{\alpha}(\mathcal{C}; \mathcal{H}) := \inf \left\{ \ln |\mathcal{H}_0| : \mathcal{H}_0 \subseteq \mathcal{H},\; \forall c \in \mathcal{C},\; \forall D \in \Delta(\mathcal{X}),\; \exists h \in \mathcal{H}_0 \text{ with } \mathrm{err}_{D,c}(h) \le \alpha \right\}.$$

*(We write $\mathrm{PRDim}(\mathcal{C})$, $\mathrm{Cov}_\alpha(\mathcal{C})$, and $\mathrm{DRDim}_\alpha(\mathcal{C})$ for the improper case $\mathcal{H} = \{0,1\}^{\mathcal{X}}$, and add the superscript $^{\mathrm{prop}}$ for the proper case $\mathcal{H} = \mathcal{C}$.)*

### Proposition 1.1 (Exact LP Minimax Reduction & Equivalence to $R^{1\text{-way}}$)
For every finite concept class $\mathcal{C}$, every $\alpha \in (0,1/2)$, and $\mathcal{H} \in \{\{0,1\}^{\mathcal{X}}, \mathcal{C}\}$:
1. **Exact LP Collapse:** For every $\beta \in (0, 1)$,
   $$\ln \mathrm{Cov}_\alpha(\mathcal{C}; \mathcal{H}) - \ln\frac{1}{1-\beta} \;\le\; \mathrm{PRDim}_{\alpha,\beta}(\mathcal{C}; \mathcal{H}) \;\le\; \ln\!\left(\mathrm{Cov}_\alpha(\mathcal{C}; \mathcal{H}) \ln\frac{1}{\beta} + 1\right).$$
   In particular, for every $\beta \in (0, 1/2]$ (including $\beta = 1/4$ and all small $\beta$):
   $$\ln \mathrm{Cov}_\alpha(\mathcal{C}; \mathcal{H}) - \ln\frac{1}{1-\beta} \;\le\; \mathrm{PRDim}_{\alpha,\beta}(\mathcal{C}; \mathcal{H}) \;\le\; \ln \mathrm{Cov}_\alpha(\mathcal{C}; \mathcal{H}) + \ln\ln\frac{1}{\beta} + 1.$$
   By Sion's Minimax Theorem, the dual packing value satisfies
   $$\mathrm{Cov}_{\alpha}(\mathcal{C}; \mathcal{H}) \;=\; \sup_{\nu \in \Delta(\mathcal{C} \times \Delta(\mathcal{X}))} \frac{1}{\max_{h \in \mathcal{H}} \Pr_{(c,D)\sim\nu}[\mathrm{err}_{D,c}(h) \le \alpha]}.$$
2. **Pure-DP Sample Complexity (BNS 2013/2019):** At $\varepsilon = 1, \beta = 1/4$:
   $$\ln \mathrm{Cov}_\alpha(\mathcal{C}; \mathcal{H}) - \ln(4/3) \;\le\; n_{\mathrm{pure}}(\mathcal{C}; \mathcal{H}, \alpha) \;\le\; O\!\left(\frac{\ln \mathrm{Cov}_{\alpha/2}(\mathcal{C}; \mathcal{H}) + 1}{\alpha}\right).$$
3. **One-Way Randomized Communication Complexity (Feldman–Xiao 2014/2015):** For improper learning ($\mathcal{H} = \{0,1\}^{\mathcal{X}}$) and any constant $\alpha \in (0, 1/2)$,
   $$\mathrm{PRDim}_{\alpha, 1/4}(\mathcal{C}) \;=\; \Theta_\alpha\big(R^{1\text{-way}}(\mathrm{EVAL}_{\mathcal{C}})\big),$$
   where Alice holds $c \in \mathcal{C}$, Bob holds $x \in \mathcal{X}$, and Alice sends one public-coin message so Bob outputs $c(x)$ with error $\le 1/3$.
4. **Geometric Formulation of $\mathrm{DRDim}_\alpha$:** By Von Neumann's Minimax Theorem, a deterministic set $\mathcal{H}_0 \subseteq \mathcal{H}$ is an $\alpha$-representation of $\mathcal{C}$ if and only if
   $$\forall c \in \mathcal{C},\; \exists p \in \Delta(\mathcal{H}_0) \text{ such that } \forall x \in \mathcal{X},\; \left|c(x) - \sum_{h\in\mathcal{H}_0} p_h h(x)\right| \le \alpha, \qquad \text{i.e., } \mathcal{C} \subseteq \mathrm{conv}(\mathcal{H}_0) + [-\alpha, \alpha]^{\mathcal{X}}.$$

*Proof sketch of (1) & (3).*
- **(1)** Given $\mu \in \Delta(\mathcal{H})$ with $\inf_{c,D} \mu(B_\alpha(c,D)) = 1/M$ (note $M = \mathrm{Cov}_\alpha \ge 1$), drawing $m = \lceil M \ln(1/\beta)\rceil$ i.i.d. hypotheses from $\mu$ misses $B_\alpha(c,D)$ with probability $\le (1-1/M)^m \le e^{-m/M} \le \beta$, giving $\mathrm{PRDim}_{\alpha,\beta} \le \ln m \le \ln(M\ln(1/\beta) + 1)$. When $\beta \in (0, 1/2]$, $M\ln(1/\beta) \ge \ln 2$, so $M\ln(1/\beta) + 1 \le (1 + 1/\ln 2) M\ln(1/\beta) < e \cdot M\ln(1/\beta)$, yielding $\ln m < \ln M + \ln\ln(1/\beta) + 1$. Conversely, given $\mathcal{P}$ with $\sup_{\mathcal{H}_0} \ln|\mathcal{H}_0| \le k$, sampling $\mathcal{H}_0 \sim \mathcal{P}$ and $h \sim \mathrm{Unif}(\mathcal{H}_0)$ defines $\mu \in \Delta(\mathcal{H})$ with $\mu(B_\alpha(c,D)) \ge (1-\beta)e^{-k}$.
- **(3)** Given a $k$-bit public-coin 1-way protocol with error $\le 1/3$, repeating $O(\ln(1/\alpha))$ times independently and taking the majority vote reduces pointwise error to $\le \alpha/4$ with $k' = O_\alpha(k)$ bits; each public coin $r$ induces $\mathcal{H}_r = \{x \mapsto b(m,x,r) : m \in \{0,1\}^{k'}\}$ of size $\le 2^{k'}$, and Markov's inequality gives $\Pr_r[\mathrm{err}_{D,c}(h_{r,M(c,r)}) \le \alpha] \ge 3/4$, so $\mathrm{PRDim}_{\alpha,1/4}(\mathcal{C}) \le k'\ln 2 = O_\alpha(k)$. Conversely, given a $(\alpha, 1/4)$-probabilistic representation of size $k$, first apply Part (1) to reduce the failure probability from $1/4$ to $\beta' := \frac{1/2 - \alpha}{2} \in (0, 1/4)$ at an additive $O_\alpha(1)$ cost: $k' := \mathrm{PRDim}_{\alpha,\beta'}(\mathcal{C}) \le k + O_\alpha(1)$. Then for every $(c, D)$,
  $$\mathbb{E}_{\mathcal{H}\sim\mathcal{P}'}\!\left[\min_{h\in\mathcal{H}} \mathrm{err}_{D,c}(h)\right] \;\le\; (1 - \beta')\alpha + \beta' \;\le\; \alpha + \beta' \;=\; \frac{1}{2} - \frac{1/2 - \alpha}{2} \;<\; \frac{1}{2}.$$
  By Von Neumann's Minimax Theorem on the finite zero-sum game between Alice (selecting a mixed strategy $\{q_{c,\mathcal{H}} \in \Delta(\mathcal{H})\}_{\mathcal{H} \in \mathrm{supp}(\mathcal{P}')}$) and Bob (selecting $x \in \mathcal{X}$), for each $c \in \mathcal{C}$ there exists a randomized selector $\{q_{c,\mathcal{H}}\}$ with pointwise error $\mathbb{E}_{\mathcal{H}}\Pr_{h \sim q_{c,\mathcal{H}}}[h(x) \neq c(x)] \le \frac{1}{2} - \frac{1/2-\alpha}{2}$ for all $x \in \mathcal{X}$. Using $\mathcal{H} \sim \mathcal{P}'$ as public coins and private randomness to draw $h \sim q_{c,\mathcal{H}}$, Alice sends the $\lceil k'/\ln 2 \rceil$-bit index of $h$ in $\mathcal{H}$; $O((1-2\alpha)^{-2})$ independent repetitions with majority vote boost the error to $\le 1/3$. $\square$

### 1.1 Relation to Prior Literature & Alon–Moran–Schefler–Yehudayoff (COLT 2024)

Any serious account of Open Problem #5 must situate itself cleanly against five landmark results:
1. **Alon–Moran–Schefler–Yehudayoff (COLT 2024, arXiv:2304.03996), *A Unified Characterization of Private Learnability via Graph Theory*:** Proves that a concept class $\mathcal{C}$ is (improperly) pure-DP PAC learnable **if and only if its fractional clique dimension is finite**. This is the closest existing combinatorial answer to Part 1 of Open Problem #5. Crucially:
   - It is **qualitative** (characterizing finiteness of pure-DP sample complexity), leaving the **quantitative** polynomial dependence between fractional clique dimension and $\mathrm{PRDim}(\mathcal{C})$ open.
   - It is **fully compatible** with our barriers in Section 2 (Theorems 2.3–2.4), precisely because the fractional clique dimension is a *global*, LP-type graph parameter rather than a finite forbidden-submatrix, nested finite-family shattering, or first-order local property.
2. **Feldman–Xiao (2014/2015, arXiv:1402.6278):** Established the equivalence $\mathrm{PRDim}(\mathcal{C}) = \Theta(R^{1\text{-way}}(\mathrm{EVAL}_{\mathcal{C}}))$ (Proposition 1.1(3) / Observation 2.5) and already demonstrated that $\mathrm{LDim} = 2$ does not bound $\mathrm{PRDim}$, using lines in $\mathbb{Z}_p^2$ (the affine counterpart of $\mathrm{PG}(2,q)$) to obtain $\mathrm{LDim} = 2$ with $\mathrm{PRDim} = \Theta(\log p)$.
3. **Esperet–Harms–Kupavskii (2022, arXiv:2202.09253, Theorem 1.1) & Harms–Wild–Zamaraev (STOC 2022, arXiv:2111.03639):** Proved $O(a)$-bit randomized adjacency sketches for graphs of arboricity $a$ (tight for monotone graph classes) and investigated constant-cost randomized communication $\mathrm{BPP}^0$. Lemma 2.1 adapts these arboricity sketches to $\mathrm{PRDim}$ with explicit constants ($11\ln 2$ for forests) and arbitrary row/column complementations.
4. **Bun–Nissim–Stemmer–Vadhan (2015, arXiv:1504.07553, Theorem 7.2):** Proved that over an infinite domain, **no pure-DP learner (even improper) outputting from a countable hypothesis class $\mathcal{H}$** can learn $\mathrm{POINT}_{\mathbb{N}}$ — and consequently no *algorithm* (whose outputs admit finite descriptions) can pure-DP learn $\mathrm{POINT}_{\mathbb{N}}$. Their truncation argument also yields a short proof of the countable-$\mathcal{C}$ case of Theorem 3.3(2), whereas our Theorem 3.2 + Lemma 3.2a gives both the sharp quantitative $\ln\ln|\mathcal{C}|$ floor and the uncountable-$\mathcal{C}$ case.
5. **Beimel–Nissim–Stemmer (2013/2019, JMLR 20):** Introduced $\mathrm{PRDim}$, proved Newman-style derandomization $\mathrm{DRepDim} = O(\mathrm{RepDim} + \ln d)$ (which Theorem 3.4 sharpens for proper learning by absorbing the $\ln\ln|\mathcal{C}|$ overhead into the universal floor), and observed in §6.2 that accuracy boosting fails and $\alpha$-dependence is necessary for restricted hypothesis spaces (motivating our quantitative exponential phase transition in Theorem 3.5).

### 1.2 Consolidated Failure Table of 12 Standard Dimensions Against $\mathrm{PRDim}(\mathcal{C})$

Every established local, online-learning, geometric, and algebraic complexity parameter fails to characterize $\mathrm{PRDim}(\mathcal{C})$ up to polynomial factors (in fact, each exhibits an exponential or unbounded separation):

| Candidate Dimension $D(\mathcal{C})$ | Separating Concept Class $\mathcal{C}$ | Value of $D(\mathcal{C})$ | Value of $\mathrm{PRDim}(\mathcal{C})$ | Gap Type |
|---|---|---|---|---|
| **VC dimension** $\mathrm{VC}(\mathcal{C})$ | $\mathrm{THRESH}_N$ or $\mathrm{PG}(2,q)$ | $1$ / $2$ | $\Theta(\log N)$ / $\Theta(\log q)$ | Unbounded (too small) |
| **Dual VC dimension** $\mathrm{VC}(\mathcal{C}^*)$ | $\mathrm{THRESH}_N$ or $\mathrm{PG}(2,q)$ | $1$ / $2$ | $\Theta(\log N)$ / $\Theta(\log q)$ | Unbounded (too small) |
| **Littlestone dimension** $\mathrm{LDim}(\mathcal{C})$ | Lines in $\mathbb{Z}_p^2$ (FX'14) / $\mathrm{PG}(2,q)$ / $W(q)$ | $2$ | $\Theta(\log q)$ | Unbounded (too small) |
| **Dual Littlestone** $\mathrm{LDim}(\mathcal{C}^*)$ | $\mathrm{PG}(2,q)$ or $W(q)$ | $2$ | $\Theta(\log q)$ | Unbounded (too small) |
| **Threshold dimension** $\mathrm{TD}(\mathcal{C})$ | $\mathrm{PG}(2,q)$ or $W(q)$ | $2$ | $\Theta(\log q)$ | Unbounded (too small) |
| **Star number** $\mathfrak{s}(\mathcal{C})$ | $\mathrm{POINT}_N$ | $N-1$ | $O(1)$ | Unbounded (too large) |
| **Eluder dimension** | $\mathrm{POINT}_N$ | $N-1$ | $O(1)$ | Unbounded (too large) |
| **Disagreement coeff.** $\theta(\mathcal{C})$ | $\mathrm{POINT}_N$ | $\Theta(N)$ | $O(1)$ | Unbounded (too large) |
| **$\log(\mathrm{sign\text{-}rank})$** ($\mathrm{UPP}$) | $\mathrm{THRESH}_N$ | $O(1)$ | $\Theta(\log N)$ | Unbounded (too small) |
| **$\log(\mathrm{mc})$ / $R^{\text{2-way}}$** | $\mathrm{INDEX}_n$ / $\mathrm{THRESH}_N$ | $O(\log n)$ / $O(\log\log N)$ | $\Theta(n)$ / $\Theta(\log N)$ | Exponential (too small) |
| **$\log(\mathrm{rank}_{\mathbb{R}})$, $\log(\mathrm{rank}_{\mathbb{F}_2})$** | $\mathrm{POINT}_N$ and $\mathrm{INDEX}_n$ | $\log N$ (too big) / $\log n$ (too small) | $O(1)$ / $\Theta(n)$ | Unbounded & Exponential |
| **Arboricity $a(G)$** (and $\log a(G)$) | $\overline{\mathrm{POINT}}_N$ and $\mathrm{INDEX}_n$ | $\lceil N/2 \rceil$ / $\log n$ | $O(1)$ / $\Theta(n)$ | Unbounded & Exponential |

*(Notes: Feldman–Xiao 2014/2015 established the $\mathrm{LDim} = 2$ vs. $\mathrm{PRDim} = \Theta(\log p)$ separation via lines in $\mathbb{Z}_p^2$; $\mathrm{PG}(2,q)$ is its projective counterpart at girth $6$, symplectic generalized quadrangles $W(q)$ extend this to girth $8$, and Theorem 2.2 extends it to unbounded girth $\Omega(\sqrt{\log N})$. Every $K_{2,2}$-free incidence matrix [girth $\ge 6$] automatically satisfies $\mathrm{VC}, \mathrm{VC}^*, \mathrm{LDim}, \mathrm{LDim}^*, \mathrm{TD} \le 2$. For $\mathrm{POINT}_N = \{1_1, \dots, 1_N\}$ without $\mathbf{0}$, $\mathrm{Eluder}(\mathrm{POINT}_N) = N - 1$ since after $N-1$ zero evaluations only one point function survives; for $\overline{\mathrm{POINT}}_N$, Nash-Williams gives $a(\overline{\mathrm{POINT}}_N) = \lceil N(N-1)/(2N-1)\rceil = \lceil N/2\rceil$.)*

---

## 2. Concise Structural Barriers for Improper Pure-DP Learning

We present concise barrier observations proving why *no* finite forbidden-submatrix list, nested finite-family shattering dimension, or first-order/local graph property can characterize $\mathrm{PRDim}(\mathcal{C})$. These barriers explain structurally why existing qualitative characterizations (such as AMSY 2024's fractional clique dimension) and any future quantitative characterization must be *global* and *non-local*.

### Lemma 2.1 (Complemented Forests & Arboricity; Refining EHK 2022 / HWZ 2022)
Let $G = (\mathcal{C}, \mathcal{X}, E)$ be any (finite or countably infinite) bipartite graph of arboricity $a$ (i.e., $E$ partitions into $a$ forests), and let $M \in \{0,1\}^{\mathcal{C}\times\mathcal{X}}$ be obtained from the incidence matrix of $G$ by arbitrary row and column complementations: $M_{c,x} = \mathbf{1}[(c,x)\in E] \oplus r_c \oplus s_x$.
1. If $G$ is a **forest** ($a = 1$), then
   $$R^{1\text{-way}}_{1/16}(M) \;\le\; 11, \qquad \mathrm{PRDim}_{1/4,1/4}(M) \;\le\; 11\ln 2 \;\approx\; 7.625, \qquad \ln \mathrm{Cov}_{1/4}(M) \;\le\; 11\ln 2 + \ln(4/3) < 8.$$
2. For general **arboricity $a \ge 1$**,
   $$R^{1\text{-way}}_{1/16}(M) \;\le\; 32a + \lceil \log_2(32a)\rceil + 1, \qquad \mathrm{PRDim}_{1/4,1/4}(M) \;\le\; \big(32a + \lceil \log_2(32a)\rceil + 1\big)\ln 2 \;=\; O(a).$$
   This matches Esperet–Harms–Kupavskii (2022, Theorem 1.1) up to constants (adding explicit constants and arbitrary row/column complementations) and is tight up to constants on $\mathcal{C} = \binom{[N]}{a}$ ($a(G) \le a$, $\mathrm{VC} = a$).

*Remark (Uncountable Hypothesis Space for Infinite Graphs).* When $\mathcal{X}$ is countably infinite, the randomized construction below draws random hash functions from an uncountable product measure, so the resulting improper learner outputs hypotheses from the **uncountable** space $\{0,1\}^{\mathcal{X}}$. By Bun–Nissim–Stemmer–Vadhan (2015, Theorem 7.2), no pure-DP learner restricted to a *countable* hypothesis space can learn even $\mathrm{POINT}_{\mathbb{N}}$ ($a = 1$). Thus Lemma 2.1's infinite-class learnability is strictly **information-theoretic**.

*Proof.*
1. Root every connected component of the forest $F$ at an arbitrary vertex. Then every $c \in \mathcal{C}$ has at most one parent $p(c) \in \mathcal{X} \cup \{\bot_1\}$ and every $x \in \mathcal{X}$ has at most one parent $p(x) \in \mathcal{C} \cup \{\bot_2\}$, with $(c,x)\in E \iff (x = p(c)) \vee (c = p(x))$. Let $h_1 : \mathcal{X} \cup \{\bot_1\} \to \{0,1\}^5$ and $h_2 : \mathcal{C} \cup \{\bot_2\} \to \{0,1\}^5$ be independent uniform random hash functions (product measure on $(\{0,1\}^5)^{\mathcal{X}\cup\{\bot_1\}} \times (\{0,1\}^5)^{\mathcal{C}\cup\{\bot_2\}}$). Alice sends the $11$-bit message $(h_1(p(c)), h_2(c), r_c)$. Bob computes $\hat{e} = \mathbf{1}[h_1(p(c)) = h_1(x) \vee (p(x) \neq \bot_2 \wedge h_2(c) = h_2(p(x)))]$ and outputs $\hat{e} \oplus r_c \oplus s_x$. If $(c,x) \in E$, $\hat{e} = 1$ with probability $1$. If $(c,x) \notin E$, $p(c) \neq x$ and $p(x) \neq c$, so by union bound $\Pr[\hat{e}=1] \le 2^{-5} + 2^{-5} = 1/16$. For any $c \in \mathcal{C}$ and $D \in \Delta(\mathcal{X})$, $\mathbb{E}[\mathrm{err}_{D,c}(h_{r,M(c,r)})] \le 1/16$, so Markov's inequality yields $\Pr[\mathrm{err}_{D,c} \le 1/4] \ge 3/4$ with $|\mathcal{H}_r| \le 2^{11}$, giving $\mathrm{PRDim}_{1/4,1/4}(M) \le 11\ln 2$.
2. For arboricity $a$, orienting each of the $a$ forests away from its roots gives every vertex out-degree $\le a$: Alice has $N^+(c) \subseteq \mathcal{X}$ ($|N^+(c)| \le a$) and Bob has $N^+(x) \subseteq \mathcal{C}$ ($|N^+(x)| \le a$), with $(c,x)\in E \iff x \in N^+(c) \vee c \in N^+(x)$. Using independent shared random hashes $g : \mathcal{X} \to [32a]$ and $h_2 : \mathcal{C} \to [2^{\lceil\log_2(32a)\rceil}]$, Alice sends the $32a$-bit bitmap of $g(N^+(c))$ (false positive $\le a/(32a) = 1/32$), the $\lceil \log_2(32a)\rceil$-bit hash $h_2(c)$ so Bob checks $h_2(c) \in h_2(N^+(x))$ (false positive $\le a/(32a) = 1/32$), and $r_c$ ($1$ bit). True edges incur $0$ error and non-edges err with probability $\le 1/32 + 1/32 = 1/16$, with total communication $32a + \lceil\log_2(32a)\rceil + 1$ bits. Markov's inequality immediately gives $\Pr[\mathrm{err}_{D,c} \le 1/4] \ge 3/4$ and $\mathrm{PRDim}_{1/4,1/4}(M) \le (32a + \lceil\log_2(32a)\rceil + 1)\ln 2$. $\square$

### Theorem 2.2 (High-Girth Expander Theorem)
For every integer $k \ge 3$ and every sufficiently large $N$ with $d := \lfloor N^{1/(2k)} \rfloor \ge 200$ and $4 N^{-1/k} + 8 e^{-d/18} \le 1/2$, there exists a concept class $\mathcal{C}' \subseteq \{0,1\}^N$ with $|\mathcal{C}'| \ge N/2$ such that:
1. **High girth:** The bipartite incidence graph $G = (\mathcal{C}', [N], E)$ has girth $\ge 2k$ (in particular, every induced subgraph on $< 2k$ vertices is a forest, and $\mathrm{VC}, \mathrm{DualVC}, \mathrm{LDim}, \mathrm{DualLDim}, \mathrm{TD} \le 2$).
2. **Large improper pure-DP complexity:**
   $$\ln \mathrm{Cov}_{1/8}(\mathcal{C}'; \{0,1\}^N) \;\ge\; \ln\!\left(\frac{d}{202}\right) \;=\; \frac{\ln N}{2k} - O(1).$$
Setting $k = \lfloor \sqrt{\log_2 N}\rfloor$ yields a family $\{\mathcal{C}_N\}$ with **simultaneously** $\mathrm{girth}(\mathcal{C}_N) \ge 2\lfloor\sqrt{\log_2 N}\rfloor \to \infty$ and $\mathrm{PRDim}(\mathcal{C}_N) = \Omega(\sqrt{\log N}) \to \infty$.

*(Remark: Lubotzky–Phillips–Sarnak bipartite Ramanujan graphs of degree $d = 2^{\Theta(\sqrt{\log N})}$ also give an explicit algebraic witness with girth $\Theta(\sqrt{\log N})$ and $\mathrm{PRDim} = \Omega(\sqrt{\log N})$ via the Expander Mixing Lemma; the probabilistic alteration proof below is self-contained with explicit constants.)*

*Proof.* Sample $G_0 \sim G(N, N, p)$ on $\mathcal{C} \times \mathcal{X}$ ($|\mathcal{C}| = |\mathcal{X}| = N$) with $p = d/N$. Consider three events:
1. **Short cycles:** Let $X$ be the number of simple cycles in $G_0$ of length $\le 2k-2$. Then
   $$\mathbb{E}[X] \;\le\; \sum_{\ell=2}^{k-1} \frac{N^{2\ell}}{2\ell} p^{2\ell} \;=\; \sum_{\ell=2}^{k-1} \frac{d^{2\ell}}{2\ell} \;<\; d^{2k-2} \;\le\; N^{1 - 1/k}.$$
   By Markov's inequality, $\Pr[X > 4 N^{1-1/k}] < 1/4$.
2. **Degree concentration:** Let $B_{\mathrm{deg}} = \{c \in \mathcal{C} : |N_{G_0}(c)| < \frac{2}{3}d \text{ or } |N_{G_0}(c)| > 2d\}$. By Chernoff, $\Pr[c \in B_{\mathrm{deg}}] \le 2 e^{-d/18}$, so $\Pr[|B_{\mathrm{deg}}| > 8 N e^{-d/18}] < 1/4$.
3. **Simultaneous small cover:** Fix any $S \subseteq \mathcal{X}$ with $|S| \le N/3$. For each $c \in \mathcal{C}$, $|N_{G_0}(c) \cap S| \sim \mathrm{Bin}(|S|, d/N)$ has mean $\mu \le d/3$. By the Chernoff bound $\Pr[Y \ge t] \le (e\mu/t)^t e^{-\mu}$ (strictly increasing in $\mu \in (0, t]$) evaluated at $t = d/2, \mu = d/3$:
   $$q \;:=\; \Pr\!\left[|N_{G_0}(c)\cap S| \ge \frac{d}{2}\right] \;\le\; \left(\frac{2e}{3}\right)^{d/2} e^{-d/3} \;=\; \exp\!\left(-d\left(\frac{1}{2}\ln\frac{3}{2} - \frac{1}{6}\right)\right) \;<\; e^{-0.036\, d}.$$
   Since the $N$ concepts have independent neighborhoods in $G_0$, letting $M := \lceil 100 N / d \rceil$ and using $d \ge 200$:
   $$\Pr\!\left[\big|\{c \in \mathcal{C} : |N_{G_0}(c) \cap S| \ge d/2\}\big| \ge M\right] \;\le\; \binom{N}{M} q^M \;\le\; \left(\frac{e N}{M} e^{-0.036 d}\right)^M \;\le\; \exp\!\left(-N\left(3.6 - \frac{100\ln(ed/100)}{d}\right)\right) \;\le\; e^{-2.75 N} \;<\; \frac{1}{4}\cdot 2^{-N}.$$
   Union bounding over all $\le 2^N$ subsets $S \subseteq \mathcal{X}$ with $|S| \le N/3$, Event (3) fails with probability $< 1/4$.

By a union bound, there exists a realization $G_0$ satisfying (1)–(3). Form $\mathcal{C}' \subseteq \mathcal{C}$ by deleting one $\mathcal{C}$-vertex from each cycle of length $\le 2k-2$ (at most $4 N^{1-1/k}$ vertices) and deleting $B_{\mathrm{deg}}$ (at most $8 N e^{-d/18}$ vertices). Then $|\mathcal{C}'| \ge N/2$, $G = G_0[\mathcal{C}', \mathcal{X}]$ has girth $\ge 2k$, and every $c \in \mathcal{C}'$ retains its unmodified neighborhood in $G_0$ with $\frac{2}{3}d \le |N_G(c)| \le 2d$.

For each $c \in \mathcal{C}'$, define the adversary distribution $D_c := \frac{1}{2}\mathrm{Unif}(N_G(c)) + \frac{1}{2}\mathrm{Unif}(\mathcal{X})$. Fix any arbitrary hypothesis $h \in \{0,1\}^N$ and set $S = h^{-1}(1)$:
- If $|S| > N/3$: since $2d/N < 1/12$ (for large $N$), the error of $h$ on $\mathrm{Unif}(\mathcal{X})$ is $\ge \frac{|S|-2d}{N} > 1/4$, so $\mathrm{err}_{D_c, c}(h) > 1/8$ for *every* $c \in \mathcal{C}'$ ($0$ concepts covered).
- If $|S| \le N/3$: $\mathrm{err}_{D_c, c}(h) \le 1/8$ requires error $\le 1/4$ on $\mathrm{Unif}(N_G(c))$, i.e., $|N_G(c) \cap S| \ge \frac{3}{4}|N_G(c)| \ge \frac{1}{2}d$. By (3), at most $M = \lceil 100N/d\rceil \le 101 N/d$ concepts in $\mathcal{C}'$ satisfy this.

Thus $\max_{h \in \{0,1\}^N} \Pr_{c\sim\mathrm{Unif}(\mathcal{C}')}[\mathrm{err}_{D_c,c}(h) \le 1/8] \le \frac{101 N / d}{N/2} = \frac{202}{d}$. By Proposition 1.1(1) (LP duality), $\ln \mathrm{Cov}_{1/8}(\mathcal{C}'; \{0,1\}^N) \ge \ln(d/202)$. $\square$

### Theorem 2.3 (No Finite Forbidden-Submatrix or Nested Finite-Family Shattering Characterization)
Let $C_0 := 11\ln 2 \approx 7.625$ be the universal forest bound of Lemma 2.1(1). Write $A \sqsubseteq B$ if $A$ is a submatrix of $B$ up to row/column permutations and arbitrary row/column complementations.
1. **(No Finite Forbidden-Submatrix Characterization):** For any $k \ge C_0$, any finite bound $B \ge k$, and any finite set $\mathcal{F}$ of finite Boolean matrices, it is **impossible** that for all finite concept classes $\mathcal{C}$,
   $$\mathrm{PRDim}_{1/4,1/4}(\mathcal{C}) \le k \;\implies\; \mathcal{C} \text{ avoids } \mathcal{F} \;\implies\; \mathrm{PRDim}_{1/4,1/4}(\mathcal{C}) \le B.$$
2. **(No Nested Finite-Family Shattering Dimension):** Let $\mathcal{W}_1, \mathcal{W}_2, \dots$ be any sequence of **finite** families of finite Boolean matrices that is nested in the sense that every $W' \in \mathcal{W}_{m+1}$ contains some $W \in \mathcal{W}_m$ ($W \sqsubseteq W'$), and define $\mathrm{Dim}_{\mathcal{W}}(\mathcal{C}) := \sup\{m \ge 1 : \exists W \in \mathcal{W}_m,\; W \sqsubseteq M_{\mathcal{C}}\}$ (with $\sup\emptyset = 0$). (This literally encompasses $\mathrm{VC}$, $\mathrm{TD}$, and $\mathrm{LDim}$, where $\mathcal{W}_m$ for $\mathrm{LDim}$ is the finite family of all $2^m \times (2^m - 1)$ matrices realizing a depth-$m$ Littlestone tree.) Then there exist **no** functions $f_1, f_2 : \mathbb{N} \to \mathbb{R}_{\ge 0}$ with $f_1(m) \to \infty$ as $m \to \infty$ such that $f_1(\mathrm{Dim}_{\mathcal{W}}(\mathcal{C})) \le \mathrm{PRDim}_{1/4,1/4}(\mathcal{C}) \le f_2(\mathrm{Dim}_{\mathcal{W}}(\mathcal{C}))$ for all finite $\mathcal{C}$.

*Scope.* Theorem 2.3 does **not** rule out: (i) *infinite* forbidden families (which always exist trivially because improper $\mathrm{PRDim}$ is monotone under taking submatrices), (ii) forbidden families allowed to depend on $k$ and grow unboundedly with the class size, (iii) thresholds $k < C_0 = 11\ln 2$, or (iv) *global* LP-type graph parameters such as the fractional clique dimension of Alon–Moran–Schefler–Yehudayoff (2024).

*(Note on complementation invariance: column complementations preserve $\mathrm{PRDim}$ and $\ln\mathrm{Cov}$ **exactly**, whereas arbitrary row complementations preserve them only up to an additive $\pm \ln 2$ — e.g., flipping a single row of $\mathrm{EQ}_6$ raises certified $\ln\mathrm{Cov}_{1/4}$ from $\ln 5 \approx 1.609$ to $\ln 6 \approx 1.792$. The proof below never assumes exact row-complementation invariance; it applies Lemma 2.1(1) directly to complemented forests.)*

*Proof.*
1. Suppose such a finite $\mathcal{F}$ exists. Since each $F \in \mathcal{F}$ contains itself and thus fails to avoid $\mathcal{F}$, the first implication forces $\mathrm{PRDim}_{1/4,1/4}(F) > k \ge C_0$. Let $S := \max_{F\in\mathcal{F}}(\mathrm{rows}(F) + \mathrm{cols}(F))$. By Theorem 2.2 (and constant-factor error equivalence of improper $\mathrm{PRDim}_{1/8}$ and $\mathrm{PRDim}_{1/4}$ via Proposition 1.1(3)), choose $N$ large enough that $\mathcal{C}_N$ has $\mathrm{girth}(\mathcal{C}_N) > S$ and $\mathrm{PRDim}_{1/4,1/4}(\mathcal{C}_N) > B$. Every submatrix $A$ of $M_{\mathcal{C}_N}$ with $\mathrm{rows}(A) + \mathrm{cols}(A) \le S < \mathrm{girth}(\mathcal{C}_N)$ is the incidence matrix of a forest. If any $F \in \mathcal{F}$ satisfied $F \sqsubseteq M_{\mathcal{C}_N}$, then up to row/column permutations (which preserve $\mathrm{PRDim}$ exactly), $F$ would be obtained from a forest incidence matrix by arbitrary row/column complementations; Lemma 2.1(1) would then give $\mathrm{PRDim}_{1/4,1/4}(F) \le C_0 \le k$, contradicting $\mathrm{PRDim}_{1/4,1/4}(F) > k$. Hence $\mathcal{C}_N$ avoids $\mathcal{F}$ yet $\mathrm{PRDim}_{1/4,1/4}(\mathcal{C}_N) > B$, contradiction.
2. Since $f_1(m) \to \infty$, choose $m_0 \ge 1$ such that $f_1(m) > C_0$ for all $m \ge m_0$. For every $W \in \mathcal{W}_{m_0}$, we have $\mathrm{Dim}_{\mathcal{W}}(W) \ge m_0$, so $\mathrm{PRDim}_{1/4,1/4}(W) \ge f_1(\mathrm{Dim}_{\mathcal{W}}(W)) > C_0$. Since $\mathcal{W}_{m_0}$ is finite, $S := \max_{W \in \mathcal{W}_{m_0}} (\mathrm{rows}(W) + \mathrm{cols}(W)) < \infty$. Choose $N$ large enough that $\mathrm{girth}(\mathcal{C}_N) > S$ and $\mathrm{PRDim}_{1/4,1/4}(\mathcal{C}_N) > \max_{0 \le m < m_0} f_2(m)$. As in Part (1), Lemma 2.1(1) implies no $W \in \mathcal{W}_{m_0}$ satisfies $W \sqsubseteq M_{\mathcal{C}_N}$. By nestedness of $\{\mathcal{W}_m\}$, no $W' \in \mathcal{W}_m$ for any $m \ge m_0$ satisfies $W' \sqsubseteq M_{\mathcal{C}_N}$ either. Thus $\mathrm{Dim}_{\mathcal{W}}(\mathcal{C}_N) < m_0$, forcing $\mathrm{PRDim}_{1/4,1/4}(\mathcal{C}_N) \le \max_{0 \le m < m_0} f_2(m)$, contradiction. $\square$

### Theorem 2.4 (Finite-vs.-Finite First-Order / Hanf Locality Barrier)
No first-order sentence $\varphi$ in the language of bipartite incidence structures $(\mathcal{C}, \mathcal{X}, E)$ can distinguish finite concept classes with $\mathrm{PRDim}_{1/4,1/4}(\mathcal{C}) \le C_0$ from finite concept classes with $\mathrm{PRDim}_{1/4,1/4}(\mathcal{C}) > B$ for arbitrarily large $B$.

*Proof.* Fix any quantifier rank $q \ge 1$ and target bound $B > C_0$, and let $r := 3^q$. Recall the threshold form of **Hanf's Locality Theorem** for finite structures (Hanf 1965; Libkin 2004, Theorem 4.12): for any maximum degree $d$, there exists a threshold $t = t(q, d)$ such that any two finite structures of maximum degree $\le d$ that are $(r, t)$-Hanf-equivalent (for every isomorphism type $\tau$ of a pointed radius-$r$ ball, the multiplicities of $\tau$ in the two structures are either equal or both $\ge t$) satisfy the exact same first-order sentences of quantifier rank $\le q$.

Choose a prime $p \equiv 1 \pmod 4$ large enough that $d := p + 1$ yields a Lubotzky–Phillips–Sarnak (1988) **bipartite** $d$-regular Ramanujan graph $G_{N,d} = X^{p, q_{\mathrm{LPS}}}$ — taking a sufficiently large prime $q_{\mathrm{LPS}} \equiv 1 \pmod 4$ with Legendre symbol $\left(\frac{p}{q_{\mathrm{LPS}}}\right) = -1$ (infinitely many exist by Dirichlet's theorem and quadratic reciprocity) — so that $2N = |\mathrm{PGL}(2, q_{\mathrm{LPS}})| = q_{\mathrm{LPS}}(q_{\mathrm{LPS}}^2 - 1)$, $\lambda_2(G_{N,d}) \le 2\sqrt{d-1}$, and:
- $\mathrm{girth}(G_{N,d}) \ge \frac{4}{3}\log_{d-1}(2N) - O(1) > 2r + 1$, and
- by the Expander Mixing Lemma on $D_c = \frac{1}{2}\mathrm{Unif}(N(c)) + \frac{1}{2}\mathrm{Unif}(\mathcal{X})$, any $h \in \{0,1\}^N$ covers at most $O(N/d)$ concepts, yielding $\ln\mathrm{Cov}_{1/8}(G_{N,d}) = \Omega(\log d)$ and hence $\mathrm{PRDim}_{1/4,1/4}(G_{N,d}) > B$.

Now let $T_{d, 2r}$ (resp. $T'_{d, 2r}$) be the finite bipartite tree rooted in $\mathcal{C}$ (resp. $\mathcal{X}$) in which every vertex at distance $< 2r$ from the root has degree $d$ and vertices at distance $2r$ are leaves. Let $F$ be the disjoint union of $t$ copies of $T_{d, 2r}$ and $t$ copies of $T'_{d, 2r}$, and define the finite bipartite graph $H := F \sqcup G_{N,d}$.
1. **$(r, t)$-Hanf equivalence:** Since $\mathrm{girth}(G_{N,d}) > 2r + 1$, every concept vertex (resp. point vertex) of $G_{N,d}$ has radius-$r$ ball isomorphic to the full depth-$r$ $d$-regular bipartite tree rooted in $\mathcal{C}$ (resp. $\mathcal{X}$). Those exact two ball isomorphism types already appear at least $t$ times in $F$ (at the roots of the $t$ copies of $T_{d,2r}$ and $T'_{d,2r}$), and every other ball type has identical multiplicity in $F$ and $H$. By Hanf's theorem, $F$ and $H$ agree on all first-order sentences of quantifier rank $\le q$.
2. **Separation in $\mathrm{PRDim}$:** $F$ is a finite bipartite forest, so Lemma 2.1(1) gives $\mathrm{PRDim}_{1/4,1/4}(F) \le C_0$; meanwhile $G_{N,d}$ is a submatrix of $H$, so monotonicity of improper $\mathrm{PRDim}$ gives $\mathrm{PRDim}_{1/4,1/4}(H) \ge \mathrm{PRDim}_{1/4,1/4}(G_{N,d}) > B$. $\square$

### Observation 2.5 (Equivalence to $R^{1\text{-way}}(M)$ and $\mathrm{BPP}^0$; Feldman–Xiao 2014/2015)
By Proposition 1.1(3) (Feldman–Xiao 2014/2015), for every Boolean matrix $M \in \{0,1\}^{\mathcal{C}\times\mathcal{X}}$, $\mathrm{PRDim}(\mathcal{C}) = \Theta(R^{1\text{-way}}(M))$. Consequently, finding a combinatorial dimension polynomially equivalent to $\mathrm{PRDim}(\mathcal{C})$ is strictly equivalent to characterizing one-way public-coin randomized communication complexity $R^{1\text{-way}}(M)$ up to polynomial factors. Moreover, because any $c$-bit two-way public-coin protocol can be simulated one-way in at most $2^c$ bits (Alice sends her response bit for every possible interaction transcript under the shared coin), the constant-cost classes coincide: **$\mathrm{BPP}^{0, 1\text{-way}} = \mathrm{BPP}^0$**. Thus even the qualitative $O(1)$ threshold $\{\mathcal{C} : \mathrm{PRDim}(\mathcal{C}) = O(1)\}$ is equivalent to characterizing the standard constant-cost randomized communication class $\mathrm{BPP}^0$ (Harms–Wild–Zamaraev 2022; Hambardzumyan–Hatami–Hatami 2022).

---

## 3. Sharp Structural Resolution of Proper vs. Improper Pure-DP Learning

We now establish our primary new results on **proper** pure-DP learning ($\mathcal{H} = \mathcal{C}$).

### Lemma 3.1 (Pairwise Column Separation under Any Proper Cover)
Let $\mathcal{C} \subseteq \{0,1\}^{\mathcal{X}}$ be any (finite or infinite) concept class with $\ln \mathrm{Cov}_\alpha^{\mathrm{prop}}(\mathcal{C}) = k' < \infty$ at some $\alpha \in (0, 1/2)$, witnessed by a probability measure $\mu$ on $\mathcal{C}$ satisfying $\mu(B_\alpha(c, D; \mathcal{C})) \ge \delta := e^{-k'}$ for all $c \in \mathcal{C}$ and $D \in \Delta(\mathcal{X})$. Then for every pair of distinct effective points $x_1 \neq x_2 \in \mathcal{X}_{\mathrm{eff}}$,
$$\Pr_{c' \sim \mu}\big[c'(x_1) \neq c'(x_2)\big] \;\ge\; \delta \;=\; e^{-k'}.$$

*Proof.* Since $x_1 \neq x_2 \in \mathcal{X}_{\mathrm{eff}}$, there exists $c \in \mathcal{C}$ with $c(x_1) \neq c(x_2)$. Set $D := \frac{1}{2}\delta_{x_1} + \frac{1}{2}\delta_{x_2}$. Any $c' \in \mathcal{C}$ with $c'(x_1) = c'(x_2)$ disagrees with $c$ on exactly one of $\{x_1, x_2\}$, so $\mathrm{err}_{D,c}(c') = \frac{1}{2} > \alpha$. Contrapositively, $B_\alpha(c, D; \mathcal{C}) \subseteq \{c' \in \mathcal{C} : c'(x_1) \neq c'(x_2)\}$, so $\Pr_{c'\sim\mu}[c'(x_1) \neq c'(x_2)] \ge \mu(B_\alpha(c, D; \mathcal{C})) \ge \delta$. $\square$

### Theorem 3.2 (Universal Dual-VC Lower Bound on Proper Pure-DP)
For *every* concept class $\mathcal{C}$ with $|\mathcal{C}| \ge 2$ distinct concepts, $d = \mathrm{VC}(\mathcal{C}) \ge 1$, $d^* = \mathrm{VC}(\mathcal{C}^*) \ge 1$, and *every* $\alpha \in (0, 1/2)$:
$$\ln \mathrm{Cov}_{\alpha}^{\mathrm{prop}}(\mathcal{C}) \;\ge\; \frac{\ln |\mathcal{X}_{\mathrm{eff}}|}{d^*} - 4 \qquad \text{and} \qquad \ln \mathrm{Cov}_{\alpha}^{\mathrm{prop}}(\mathcal{C}) \;\ge\; \frac{\ln |\mathcal{C}|}{d \cdot d^*} - 5.$$
*(The only excluded non-trivial case is $d^* = 0$, which occurs solely when every concept is constant, i.e., $|\mathcal{X}_{\mathrm{eff}}| = 1, |\mathcal{C}| = 2, \mathcal{C} = \{\mathbf{0}, \mathbf{1}\}$, where $\ln\mathrm{Cov}_\alpha^{\mathrm{prop}}(\mathcal{C}) = \ln 2$.)*

*Proof.* Let $k' = \ln \mathrm{Cov}_\alpha^{\mathrm{prop}}(\mathcal{C})$ and $\delta = e^{-k'}$. Take any finite subset $F \subseteq \mathcal{X}_{\mathrm{eff}}$, viewed as dual functions $f_x : \mathcal{C} \to \{0,1\}$, $f_x(c) = c(x)$. Since $F$ is finite, $\mu$ pushes forward to a probability measure on the finite set of $\le 2^{|F|}$ equivalence classes of $\mathcal{C}$ induced by $F$, preserving $L_1(\mu)$ distances and dual VC dimension $\le d^*$. By Lemma 3.1, $F$ is $\delta$-separated in $L_1(\mu)$. By Haussler's Packing Lemma (1995, Theorem 1; valid for any probability measure on a finite set by rational approximation),
$$|F| \;\le\; e (d^* + 1) \left(\frac{2e}{\delta}\right)^{d^*} \;=\; e(d^*+1)(2e \cdot e^{k'})^{d^*}.$$
Since this holds for every finite $F \subseteq \mathcal{X}_{\mathrm{eff}}$, $|\mathcal{X}_{\mathrm{eff}}|$ is finite and satisfies the same bound. Taking natural logarithms:
$$\ln |\mathcal{X}_{\mathrm{eff}}| \;\le\; 1 + \ln(d^*+1) + d^*(1 + \ln 2 + k') \;\le\; d^*(k' + 4)$$
(using $1 + \ln(d^*+1) + d^*(1+\ln 2) \le d^*(2 + 2\ln 2) < 4 d^*$ for all $d^* \ge 1$), giving $k' \ge \frac{\ln |\mathcal{X}_{\mathrm{eff}}|}{d^*} - 4$. By the Sauer–Shelah Lemma, $|\mathcal{C}| \le (e|\mathcal{X}_{\mathrm{eff}}|/d)^d$, so $\ln|\mathcal{C}| \le d(\ln|\mathcal{X}_{\mathrm{eff}}| + 1) \le d(d^*(k'+4) + 1) \le d d^*(k'+5)$, giving $k' \ge \frac{\ln|\mathcal{C}|}{d d^*} - 5$. $\square$

### Lemma 3.2a (Direct Parseval Bound on Dual VC Dimension)
For *every* concept class $\mathcal{C} \subseteq \{0,1\}^{\mathcal{X}}$ (finite or infinite), *every* hypothesis space $\mathcal{H} \subseteq \{0,1\}^{\mathcal{X}}$, and *every* $\alpha \in (0, 1/2)$ with $k' := \ln\mathrm{Cov}_\alpha(\mathcal{C}; \mathcal{H}) < \infty$:
$$d^* \;:=\; \mathrm{VC}(\mathcal{C}^*) \;\le\; \frac{e^{k'}}{(1 - 2\alpha)^2}.$$

*Proof.* Let $\mu$ be a probability measure on $\mathcal{H}$ with $\mu(B_\alpha(c, D; \mathcal{H})) \ge \delta := e^{-k'}$ for all $(c, D)$. Suppose $m$ concepts $c_1, \dots, c_m \in \mathcal{C}$ are shattered by $\mathcal{X}$, so for each $y \in \{0,1\}^m$ there exists $x_y \in \mathcal{X}$ with $c_i(x_y) = y_i$ for all $i \in [m]$ (the $2^m$ points $x_y$ are automatically distinct). Set $D := \mathrm{Unif}(\{x_y : y \in \{0,1\}^m\}) \in \Delta(\mathcal{X})$.

For any $h \in \mathcal{H}$, define $f_h : \{-1, +1\}^m \to \{-1, +1\}$ by $f_h(z) := 1 - 2 h(x_{y(z)})$, where $y(z)_i = (1 - z_i)/2 \in \{0,1\}$ so $z_i = 1 - 2 c_i(x_{y(z)})$. Then for each $i \in [m]$, the degree-$1$ Fourier coefficient of $f_h$ satisfies
$$\widehat{f_h}(\{i\}) \;:=\; \mathbb{E}_{z \sim \mathrm{Unif}(\{-1,+1\}^m)}[f_h(z) z_i] \;=\; 1 - 2\,\mathrm{err}_{D, c_i}(h).$$
If $h \in B_\alpha(c_i, D; \mathcal{H})$, then $\widehat{f_h}(\{i\}) \ge 1 - 2\alpha > 0$, so $\widehat{f_h}(\{i\})^2 \ge (1 - 2\alpha)^2$. By Parseval's identity (Bessel's inequality for the orthonormal coordinate characters $\{z_i\}_{i=1}^m$ on $\{-1,+1\}^m$),
$$\sum_{i=1}^m \widehat{f_h}(\{i\})^2 \;\le\; \mathbb{E}_z[f_h(z)^2] \;=\; 1 \implies \sum_{i=1}^m \mathbf{1}\big[h \in B_\alpha(c_i, D; \mathcal{H})\big] \;\le\; \frac{1}{(1 - 2\alpha)^2}.$$
Integrating over $h \sim \mu$ (each event depends on finitely many evaluations $\{h(x_y)\}$, hence is measurable):
$$m \cdot e^{-k'} \;\le\; \sum_{i=1}^m \mu(B_\alpha(c_i, D; \mathcal{H})) \;=\; \mathbb{E}_{h \sim \mu}\!\left[\sum_{i=1}^m \mathbf{1}\big[h \in B_\alpha(c_i, D; \mathcal{H})\big]\right] \;\le\; \frac{1}{(1 - 2\alpha)^2},$$
yielding $m \le e^{k'}/(1 - 2\alpha)^2$. Since $m$ was arbitrary, $d^* \le e^{k'}/(1 - 2\alpha)^2$. $\square$

### Theorem 3.3 (Sharp Universal Double-Logarithmic Floor & Complete Infinite-Class Dichotomy)
For *every* concept class $\mathcal{C}$ with $|\mathcal{C}| \ge 3$ distinct concepts and *every* $\alpha \in (0, 1/2)$ *(for the trivial edge case $|\mathcal{C}| = 2$, $\ln\mathrm{Cov}_\alpha^{\mathrm{prop}}(\mathcal{C}) = \ln 2$)*:
1. **Sharp Universal Floor (Exact Leading Constant $1$):**
   $$\ln \mathrm{Cov}_{\alpha}^{\mathrm{prop}}(\mathcal{C}) \;\ge\; \ln\ln|\mathcal{C}| - 2\ln(\ln\ln|\mathcal{C}| + 5) - \ln\!\left(\frac{1}{(1 - H_2(\alpha))\ln 2 \cdot (1 - 2\alpha)^2}\right) \;=\; \ln\ln|\mathcal{C}| - 2\ln\ln\ln|\mathcal{C}| - O_\alpha(1),$$
   and whenever $|\mathcal{X}_{\mathrm{eff}}| \ge 3$:
   $$\ln \mathrm{Cov}_{\alpha}^{\mathrm{prop}}(\mathcal{C}) \;\ge\; \ln\ln|\mathcal{X}_{\mathrm{eff}}| - \ln(\ln\ln|\mathcal{X}_{\mathrm{eff}}| + 4) - 2\ln\frac{1}{1 - 2\alpha}.$$
2. **Complete Dichotomy for Infinite Classes:** A concept class $\mathcal{C}$ (countable or uncountable) admits a proper pure $\varepsilon$-DP $(\alpha, \beta)$-PAC learner (for any $\alpha < 1/2, \beta < 1, \varepsilon > 0$) **if and only if** $|\mathcal{C}| < \infty$.
   - *Information-theoretic caveat (Bun–Nissim–Stemmer–Vadhan 2015, Theorem 7.2):* Improper pure-DP learning succeeds on infinite classes ($\mathrm{POINT}_{\mathbb{N}}$, $\binom{\mathbb{N}}{k}$, infinite forests) **only when the learner may output from an uncountable hypothesis space** $\{0,1\}^{\mathbb{N}}$. Over any *countable* hypothesis space (including all computable algorithms with finitely described outputs), neither proper nor improper pure-DP learning succeeds on $\mathrm{POINT}_{\mathbb{N}}$.
3. **Sharpness (Matching Leading Constant $1$, and Additive-Constant Exactness on $\mathcal{C}_N$):** For every $\alpha \in (0, 1/2)$ and sufficiently large $N$, the augmented point class $\mathcal{C}_N = \mathrm{POINT}_N \cup \mathcal{H}_1$ (constructed in Theorem 3.5 below) has $|\mathcal{C}_N| = N + O_\alpha(\log N)$ and satisfies
   $$\ln(|\mathcal{H}_1| - 1) \;\le\; \ln \mathrm{Cov}_{\alpha}^{\mathrm{prop}}(\mathcal{C}_N) \;\le\; \mathrm{DRDim}_{\alpha}^{\mathrm{prop}}(\mathcal{C}_N) \;\le\; \ln|\mathcal{H}_1| \;=\; \ln\ln|\mathcal{C}_N| + O_\alpha(1).$$
   Thus the universal floor in (1) matches $\mathcal{C}_N$ to leading order with exact constant $1$ (up to $2\ln\ln\ln|\mathcal{C}| + O_\alpha(1)$), and $\ln\mathrm{Cov}_\alpha^{\mathrm{prop}}(\mathcal{C}_N)$ itself is pinned to $\ln\ln|\mathcal{C}_N| + O_\alpha(1)$ up to an additive constant.

*Proof.*
1. Since $|\mathcal{C}| \ge 3$ distinct concepts cannot all be constant, both $d = \mathrm{VC}(\mathcal{C}) \ge 1$ and $d^* = \mathrm{VC}(\mathcal{C}^*) \ge 1$ hold automatically; moreover, any two distinct concepts disagree on some $x$, so $D = \delta_x$ gives $k' := \ln\mathrm{Cov}_\alpha^{\mathrm{prop}}(\mathcal{C}) \ge \ln 2 > 0$. If $k' = \infty$ the inequalities are trivial, so assume $k' < \infty$.
   - *Primal VC bound:* If $S \subseteq \mathcal{X}$ is shattered by $\mathcal{C}$ of size $d$, taking $D = \mathrm{Unif}(S)$ and $c_y \in \mathcal{C}$ realizing each $y \in \{0,1\}^d$: any $h \in \mathcal{C}$ covers at most $\sum_{i \le \alpha d} \binom{d}{i} \le 2^{H_2(\alpha) d}$ patterns $y$, so $2^d e^{-k'} \le \sum_y \mu(B_\alpha(c_y, D)) \le 2^{H_2(\alpha) d}$, yielding
     $$d \;\le\; \frac{k'}{(1 - H_2(\alpha))\ln 2}.$$
   - *Dual VC bound:* Lemma 3.2a gives $d^* \le e^{k'}/(1 - 2\alpha)^2$.
   - *Combining with Theorem 3.2:* Substituting into $\ln|\mathcal{X}_{\mathrm{eff}}| \le d^*(k' + 4)$ and $\ln|\mathcal{C}| \le d \cdot d^*(k' + 5)$ gives
     $$\ln|\mathcal{X}_{\mathrm{eff}}| \;\le\; \frac{(k' + 4)e^{k'}}{(1 - 2\alpha)^2}, \qquad \ln|\mathcal{C}| \;\le\; \frac{k'(k' + 5)}{(1 - H_2(\alpha))\ln 2 \cdot (1 - 2\alpha)^2} \, e^{k'}.$$
     Let $L := \ln\ln|\mathcal{C}| > 0$ (since $|\mathcal{C}| \ge 3$) and $C_\alpha := \ln\big(\frac{1}{(1-H_2(\alpha))\ln 2 \cdot (1-2\alpha)^2}\big) > 0$. Taking $\ln$ of the second inequality gives $L \le k' + \ln(k'(k'+5)) + C_\alpha \le k' + 2\ln(k'+5) + C_\alpha$. If $k' \ge L$, then $k' \ge L - 2\ln(L+5) - C_\alpha$ holds trivially; if $k' < L$, then $2\ln(k'+5) < 2\ln(L+5)$, yielding $k' \ge L - 2\ln(L+5) - C_\alpha$ as well. The exact same case split ($k' \ge L_X$ vs. $k' < L_X$) on $L_X := \ln\ln|\mathcal{X}_{\mathrm{eff}}| > 0$ yields $k' \ge L_X - \ln(L_X + 4) - 2\ln\frac{1}{1-2\alpha}$.
2. If $|\mathcal{C}| < \infty$, the Exponential Mechanism over $\mathcal{C}$ is a proper pure-DP PAC learner with $O(\frac{\ln|\mathcal{C}|}{\alpha\varepsilon})$ samples. Conversely, if $A$ is a proper $\varepsilon$-DP $(\alpha,\beta)$-PAC learner with sample complexity $n$, then $\mu = \mathrm{law}(A(S_0))$ (for any fixed dataset $S_0$ of size $n$) satisfies $\mu(B_\alpha(c, D; \mathcal{C})) \ge (1-\beta)e^{-\varepsilon n} > 0$ for all $(c,D)$ (every event in Lemma 3.1, the VC bound, and Lemma 3.2a depends on finitely many point evaluations, hence is measurable), so $k' \le \varepsilon n + \ln\frac{1}{1-\beta} < \infty$. By Theorem 3.2 and Lemma 3.2a, $d^* < \infty$ and $|\mathcal{X}_{\mathrm{eff}}| < \infty$, forcing $|\mathcal{C}| \le 2^{|\mathcal{X}_{\mathrm{eff}}|} < \infty$.
   *(Short proof for countable $\mathcal{C}$ via BNSV 2015, Theorem 7.2: if $\mathcal{C}$ is countable, $\mu$ is atomic, so some finite $\mathcal{H}_0 \subseteq \mathcal{C}$ satisfies $\mu(\mathcal{H}_0) > 1 - \delta$; then $\mathcal{H}_0$ meets every ball $B_\alpha(c,D;\mathcal{C})$, so by Lemma 3.1's argument $\mathcal{H}_0$ separates all distinct pairs in $\mathcal{X}_{\mathrm{eff}}$, forcing $|\mathcal{X}_{\mathrm{eff}}| \le 2^{|\mathcal{H}_0|}$ and $|\mathcal{C}| < \infty$. Our Theorem 3.2 + Lemma 3.2a proof above simultaneously handles uncountable $\mathcal{C}$ and proves the quantitative $\ln\ln|\mathcal{C}|$ lower bound.)*
3. Proved directly inside Theorem 3.5 below (using balanced adversary distributions $D_t = \frac{1}{2}\mathrm{Unif}(h_t^{-1}(1)) + \frac{1}{2}\mathrm{Unif}(h_t^{-1}(0))$ to singleton-isolate every $h_t \in \mathcal{H}_1 \setminus \{\mathbf{0}\}$). $\square$

### Theorem 3.4 (Full Derandomization of Proper Pure-DP Representation)
For every finite concept class $\mathcal{C}$, every $\alpha \in (0, 1/2)$, and every accuracy slack $\eta \in (0, \frac{1}{2} - \alpha)$:
$$\mathrm{DRDim}^{\mathrm{prop}}_{\alpha + \eta}(\mathcal{C}) \;\le\; 2 \ln \mathrm{Cov}_{\alpha}^{\mathrm{prop}}(\mathcal{C}) + 2\ln\!\left(\ln \mathrm{Cov}_{\alpha}^{\mathrm{prop}}(\mathcal{C}) + 5\right) + O_\alpha(1) + O\!\left(\ln\frac{1}{\eta}\right) \;=\; \big(2 + o(1)\big)\ln \mathrm{Cov}_{\alpha}^{\mathrm{prop}}(\mathcal{C}) + O_\alpha\!\left(\ln\frac{1}{\eta}\right).$$
Equivalently, up to a factor of $2 + o(1)$ (uniformly in $\alpha$, with arbitrary $\eta > 0$ accuracy slack), proper pure-DP sample complexity is deterministically characterized by the $\ell_\infty$-convex-hull cover number $\min\{\ln|\mathcal{H}_0| : \mathcal{H}_0 \subseteq \mathcal{C},\; \mathcal{C} \subseteq \mathrm{conv}(\mathcal{H}_0) + [-(\alpha+\eta), \alpha+\eta]^{\mathcal{X}}\}$.

*(Credit: Newman-style derandomization $\mathrm{DRepDim} = O(\mathrm{RepDim} + \ln d)$ appears in Beimel–Nissim–Stemmer 2019; our new contribution is proving that for proper learning the universal $\ln\ln|\mathcal{C}|$ floor of Theorem 3.3 completely absorbs the $+O(\log\log|\mathcal{C}|)$ overhead with a uniform $2 + o(1)$ factor.)*

*Proof.* If $|\mathcal{C}| \le 2$, then $\mathrm{DRDim}^{\mathrm{prop}}_{\alpha+\eta}(\mathcal{C}) \le \ln|\mathcal{C}| = \ln\mathrm{Cov}_\alpha^{\mathrm{prop}}(\mathcal{C})$ trivially, so assume $|\mathcal{C}| \ge 3$ (hence $k' := \ln\mathrm{Cov}_\alpha^{\mathrm{prop}}(\mathcal{C}) \ge \ln 2$). Let $\mu \in \Delta(\mathcal{C})$ achieve $\inf_{c,D}\mu(B_\alpha(c,D;\mathcal{C})) = e^{-k'}$. Drawing $m = \lceil e^{k'} \ln(2/\eta) \rceil$ i.i.d. concepts from $\mu$ induces a distribution $\mathcal{P}$ over finite subsets $\mathcal{H} \subseteq \mathcal{C}$ of size $\le m$ such that $\Pr_{\mathcal{H}\sim\mathcal{P}}[\exists h \in \mathcal{H} : \mathrm{err}_{D,c}(h) \le \alpha] \ge 1 - \eta/2$ for every $(c, D)$, whence
$$\mathbb{E}_{\mathcal{H} \sim \mathcal{P}}\!\left[\min_{h \in \mathcal{H}} \mathrm{err}_{D,c}(h)\right] \;\le\; \alpha + \frac{\eta}{2}.$$
Fix $c \in \mathcal{C}$ and consider the finite two-player zero-sum game in which Alice selects a choice function $f : \mathrm{supp}(\mathcal{P}) \to \mathcal{C}$ with $f(\mathcal{H}) \in \mathcal{H}$ for every $\mathcal{H} \in \mathrm{supp}(\mathcal{P})$, Bob selects $x \in \mathcal{X}_{\mathrm{eff}}$, and the payoff is $\mathbb{E}_{\mathcal{H}\sim\mathcal{P}}[\mathbf{1}[f(\mathcal{H})(x) \neq c(x)]]$. Since $\mathcal{C}$ and $\mathcal{X}_{\mathrm{eff}}$ are finite, $\mathrm{supp}(\mathcal{P})$ is finite. Against any mixed strategy $D \in \Delta(\mathcal{X}_{\mathrm{eff}})$ of Bob, Alice's best response achieves payoff $\le \alpha + \eta/2$. By **Von Neumann's Minimax Theorem**, Alice has a **mixed** strategy — equivalently, by linearity of expectation, a randomized selector $\{q_{c,\mathcal{H}} \in \Delta(\mathcal{H})\}_{\mathcal{H} \in \mathrm{supp}(\mathcal{P})}$ — satisfying
$$\mathbb{E}_{\mathcal{H}\sim\mathcal{P}}\!\left[\Pr_{h \sim q_{c,\mathcal{H}}}\!\big[h(x) \neq c(x)\big]\right] \;\le\; \alpha + \frac{\eta}{2} \qquad \forall x \in \mathcal{X}_{\mathrm{eff}}.$$

Now draw $T := \lceil \frac{2}{\eta^2} \ln(|\mathcal{C}| \cdot |\mathcal{X}_{\mathrm{eff}}| + 1) \rceil$ i.i.d. copies $\mathcal{H}_1, \dots, \mathcal{H}_T \sim \mathcal{P}$, and set $\mathcal{H}_{\mathrm{det}} := \bigcup_{t=1}^T \mathcal{H}_t \subseteq \mathcal{C}$. For each fixed pair $(c, x) \in \mathcal{C} \times \mathcal{X}_{\mathrm{eff}}$, define the independent bounded random variables
$$Z_t(c, x) \;:=\; \Pr_{h \sim q_{c,\mathcal{H}_t}}\!\big[h(x) \neq c(x)\big] \in [0, 1], \qquad t = 1, \dots, T.$$
Each $Z_t(c,x)$ has mean $\le \alpha + \eta/2$. By Hoeffding's inequality,
$$\Pr\!\left[\frac{1}{T}\sum_{t=1}^T Z_t(c, x) > \alpha + \eta\right] \;\le\; \exp\!\left(-2 T \left(\frac{\eta}{2}\right)^2\right) \;=\; \exp\!\left(-\frac{T\eta^2}{2}\right) \;\le\; \frac{1}{|\mathcal{C}| \cdot |\mathcal{X}_{\mathrm{eff}}| + 1}.$$
Union bounding over all $|\mathcal{C}| \cdot |\mathcal{X}_{\mathrm{eff}}|$ pairs $(c, x)$, with strictly positive probability there exists a realization $\mathcal{H}_1, \dots, \mathcal{H}_T$ such that $\frac{1}{T}\sum_{t=1}^T Z_t(c, x) \le \alpha + \eta$ holds simultaneously for all $(c, x) \in \mathcal{C} \times \mathcal{X}_{\mathrm{eff}}$. Fix such a realization. For any $c \in \mathcal{C}$ and any $D \in \Delta(\mathcal{X})$ (acting via its pushforward onto $\mathcal{X}_{\mathrm{eff}}$), averaging over $x \sim D$ gives
$$\frac{1}{T}\sum_{t=1}^T \mathbb{E}_{h \sim q_{c,\mathcal{H}_t}}\!\big[\mathrm{err}_{D,c}(h)\big] \;=\; \sum_{x \in \mathcal{X}_{\mathrm{eff}}} D(x) \left(\frac{1}{T}\sum_{t=1}^T Z_t(c, x)\right) \;\le\; \alpha + \eta.$$
Hence there exist $t \in [T]$ and $h \in \mathrm{supp}(q_{c,\mathcal{H}_t}) \subseteq \mathcal{H}_t \subseteq \mathcal{H}_{\mathrm{det}}$ with $\mathrm{err}_{D,c}(h) \le \alpha + \eta$. Thus $\mathcal{H}_{\mathrm{det}} \subseteq \mathcal{C}$ is a deterministic proper $(\alpha+\eta)$-cover of size $|\mathcal{H}_{\mathrm{det}}| \le m T$, giving
$$\ln|\mathcal{H}_{\mathrm{det}}| \;\le\; \ln m + \ln T \;\le\; k' + \ln\ln(|\mathcal{C}| \cdot |\mathcal{X}_{\mathrm{eff}}|) + O\!\left(\ln\frac{1}{\eta}\right).$$
Finally, from the proof of Theorem 3.3(1),
$$\ln(|\mathcal{C}| \cdot |\mathcal{X}_{\mathrm{eff}}|) \;\le\; \left(\frac{k'(k'+5)}{(1-H_2(\alpha))\ln 2} + k' + 4\right) \frac{e^{k'}}{(1-2\alpha)^2} \implies \ln\ln(|\mathcal{C}| \cdot |\mathcal{X}_{\mathrm{eff}}|) \;\le\; k' + 2\ln(k'+5) + O_\alpha(1),$$
which yields $\mathrm{DRDim}^{\mathrm{prop}}_{\alpha+\eta}(\mathcal{C}) \le 2k' + 2\ln(k'+5) + O_\alpha(1) + O(\ln(1/\eta))$. $\square$

### Theorem 3.5 (Exponential Accuracy-Threshold Phase Transition in Proper Pure-DP)
For *every* pair of accuracy thresholds $0 < \alpha_1 < \alpha_2 < 1/2$, there exists a family of concept classes $\{\mathcal{C}_N\}_{N \ge N_0}$ on domain $[N]$ with $|\mathcal{C}_N| = N + O_{\alpha_1,\alpha_2}(\log N)$ such that:
1. **Proper learning at $\alpha_2$ (pinned to $\ln\ln|\mathcal{C}_N| + O_{\alpha_1,\alpha_2}(1)$):** For $\alpha' := \frac{\alpha_1 + \alpha_2}{2}$, the class $\mathcal{C}_N = \mathrm{POINT}_N \cup \mathcal{H}_1$ satisfies
   $$\ln(|\mathcal{H}_1| - 1) \;\le\; \ln \mathrm{Cov}_{\alpha_2}^{\mathrm{prop}}(\mathcal{C}_N) \;\le\; \mathrm{DRDim}^{\mathrm{prop}}_{\alpha'}(\mathcal{C}_N) \;\le\; \ln|\mathcal{H}_1| \;=\; \ln\ln|\mathcal{C}_N| + O_{\alpha_1,\alpha_2}(1),$$
   and hence the Exponential Mechanism over $\mathcal{H}_1 \subseteq \mathcal{C}_N$ achieves
   $$n_{\mathrm{pure}}^{\mathrm{prop}}(\mathcal{C}_N;\, \alpha_2) \;=\; \Theta_{\alpha_1,\alpha_2}(\log \log N).$$
2. **Proper learning at $\alpha_1$:** $\ln \mathrm{Cov}_{\alpha_1}^{\mathrm{prop}}(\mathcal{C}_N) \ge \ln N$, hence every proper $1$-DP $(\alpha_1, 1/4)$-PAC learner requires
   $$n_{\mathrm{pure}}^{\mathrm{prop}}(\mathcal{C}_N;\, \alpha_1) \;\ge\; \ln N - \ln(4/3) \;=\; \Omega(\log N).$$
3. **Consequence:** Quantitatively strengthening the qualitative observation of Beimel–Nissim–Stemmer (2019, §6.2) that accuracy boosting breaks for restricted hypothesis spaces, **no $\alpha$-independent combinatorial parameter** can characterize proper pure-DP sample complexity up to polynomial factors simultaneously across all constant accuracies $\alpha \in (0, 1/2)$.

*Proof.* Set $\alpha' := \frac{\alpha_1 + \alpha_2}{2} \in (\alpha_1, \alpha_2)$. Since $f(\alpha) := \frac{\alpha}{1-\alpha}$ is strictly increasing on $(0, 1/2)$ with $f(1/2) = 1$, choose
$$p \;:=\; \frac{1}{2}\!\left(\frac{\alpha_1}{1-\alpha_1} + \frac{\alpha'}{1-\alpha'}\right) \in (0, 1), \qquad w := \lceil p N \rceil.$$
Since $w/N \to p$ as $N \to \infty$, pick $\gamma > 0$ small enough that $(1 - \alpha')\frac{1+\gamma}{1-\gamma} p < \alpha'$ — ensuring $(1 - \alpha')\frac{1+\gamma}{1-\gamma}\frac{w}{N} < \alpha'$ for all $N \ge N_0$ — and pick $\epsilon > 0$ small enough that $(1 - \alpha_1 - \epsilon)\frac{w-1}{N-1} > \alpha_1$ for all $N \ge N_0$. Sample $T = C(\alpha_1,\alpha_2)\ln N$ independent hypotheses $h_1, \dots, h_T$ uniformly from $\{h \in \{0,1\}^N : \sum_x h(x) = w\}$, and set $\mathcal{H}_1 := \{\mathbf{0}, h_1, \dots, h_T\}$ and $\mathcal{C}_N := \mathrm{POINT}_N \cup \mathcal{H}_1$.

- **Upper bound at $\alpha'$ (and $\alpha_2$):** For each fixed $a \in [N]$, $|S_a| := |\{t \in [T] : h_t(a)=1\}| \sim \mathrm{Bin}(T, w/N)$. For each fixed $a \neq x$, $|\{t \in [T] : h_t(a)=h_t(x)=1\}| \sim \mathrm{Bin}(T, \frac{w(w-1)}{N(N-1)})$ with $\frac{w(w-1)}{N(N-1)} < (w/N)^2$. By i.i.d. Chernoff bounds and a union bound over all $N^2$ pairs $(a,x)$, for $T = C(\alpha_1,\alpha_2)\ln N$ with sufficiently large $C(\alpha_1,\alpha_2)$, with probability $\ge 3/4$ we have $|S_a| \ge (1-\gamma)(w/N)T$ for all $a$ and $\Pr_{t\sim\mathrm{Unif}(S_a)}[h_t(x)=1] \le \frac{1+\gamma}{1-\gamma}\frac{w}{N}$ for all $a \neq x$.

- **Matching additive-constant lower bound at $\alpha_2$ (singleton isolation of $\mathcal{H}_1 \setminus \{\mathbf{0}\}$):** For each pair $1 \le t < s \le T$, the overlap $Y_{t,s} := |h_t^{-1}(1) \cap h_s^{-1}(1)|$ is hypergeometric with parameters $(N, w, w)$ and mean $w^2/N$. Setting $\delta_0 := \frac{1}{2}(1 - 2\alpha_2)(1 - p) > 0$, Hoeffding's inequality for sampling without replacement (Chvátal 1979) gives $\Pr[Y_{t,s} \ge w^2/N + \delta_0 w] \le \exp(-2\delta_0^2 w)$. Since $\binom{T}{2} = O(\ln^2 N)$ while $w = \Omega(N)$, by a union bound $Y_{t,s} < w^2/N + \delta_0 w$ holds for all $t \neq s$ with probability $1 - o(1) \ge 3/4$ (for large $N$).

Hence there exists a realization $\mathcal{H}_1$ satisfying both events simultaneously. Fix such $\mathcal{H}_1$:
1. **Deterministic $\alpha'$-cover:** For any $c \in \mathcal{C}_N$ and $D \in \Delta([N])$:
   - If $c \in \mathcal{H}_1$, pick $h = c$ (error $0$).
   - If $c = 1_a$ and $D(a) \le \alpha'$, pick $h = \mathbf{0} \in \mathcal{H}_1$ (error $D(a) \le \alpha'$).
   - If $c = 1_a$ and $D(a) > \alpha'$, then
     $$\mathbb{E}_{t\sim\mathrm{Unif}(S_a)}[\mathrm{err}_{D,1_a}(h_t)] \;=\; \sum_{x\neq a} D(x)\Pr_{t\sim\mathrm{Unif}(S_a)}[h_t(x)=1] \;\le\; (1 - D(a))\frac{1+\gamma}{1-\gamma}\frac{w}{N} \;<\; (1-\alpha')\frac{1+\gamma}{1-\gamma}\frac{w}{N} \;<\; \alpha',$$
     so there exists $h_t \in \mathcal{H}_1$ with $\mathrm{err}_{D,1_a}(h_t) < \alpha'$.
   Thus $\mathcal{H}_1 \subseteq \mathcal{C}_N$ is a deterministic proper $\alpha'$-cover of size $T + 1$, giving $\mathrm{DRDim}^{\mathrm{prop}}_{\alpha'}(\mathcal{C}_N) \le \ln|\mathcal{H}_1| = \ln\ln|\mathcal{C}_N| + O_{\alpha_1,\alpha_2}(1)$ and $n_{\mathrm{pure}}^{\mathrm{prop}}(\mathcal{C}_N; \alpha_2) = O\big(\frac{\ln|\mathcal{H}_1|}{(\alpha_2 - \alpha')^2}\big) = O_{\alpha_1,\alpha_2}(\log\log N)$.
2. **Matching $\ln(|\mathcal{H}_1| - 1)$ lower bound at $\alpha_2$:** For each $t \in [T]$, define $D_t := \frac{1}{2}\mathrm{Unif}(h_t^{-1}(1)) + \frac{1}{2}\mathrm{Unif}(h_t^{-1}(0))$. Check every $h \in \mathcal{C}_N \setminus \{h_t\}$:
   - $h = \mathbf{0}$: $\mathrm{err}_{D_t, h_t}(\mathbf{0}) = \frac{1}{2} > \alpha_2$.
   - $h = 1_a$: $\mathrm{err}_{D_t, h_t}(1_a) \ge \frac{1}{2}\cdot\frac{w-1}{w} = \frac{1}{2} - \frac{1}{2w} > \alpha_2$ (for large $N$).
   - $h = h_s$ ($s \neq t$):
     $$\mathrm{err}_{D_t, h_t}(h_s) \;=\; \frac{1}{2}\!\left(1 - \frac{Y_{t,s}}{w} + \frac{w - Y_{t,s}}{N - w}\right) \;=\; \frac{1}{2} - \frac{N(Y_{t,s} - w^2/N)}{2w(N - w)} \;>\; \frac{1}{2} - \frac{\delta_0}{2(1 - w/N)} \;>\; \alpha_2$$
     (for large $N$, since $w/N \to p$).
   Hence $B_{\alpha_2}(h_t, D_t; \mathcal{C}_N) = \{h_t\}$ for all $t \in [T]$, giving $\ln\mathrm{Cov}_{\alpha_2}^{\mathrm{prop}}(\mathcal{C}_N) \ge \ln T = \ln(|\mathcal{H}_1| - 1)$.
3. **Lower bound at $\alpha_1$:** For each $a \in [N]$, define $D_a := (\alpha_1 + \epsilon)\delta_a + (1 - \alpha_1 - \epsilon)\mathrm{Unif}([N]\setminus\{a\})$. Check every $h \in \mathcal{C}_N$:
   - If $h(a) = 0$ (covering $\mathbf{0}$, every $1_b$ for $b \neq a$, and every $h_t$ with $h_t(a) = 0$): $\mathrm{err}_{D_a, 1_a}(h) \ge \alpha_1 + \epsilon > \alpha_1$.
   - If $h = h_t \in \mathcal{H}_1$ with $h_t(a) = 1$: since $h_t$ has *exact* Hamming weight $w$, it has $w - 1$ ones on $[N]\setminus\{a\}$, so $\mathrm{err}_{D_a, 1_a}(h_t) = (1 - \alpha_1 - \epsilon)\frac{w-1}{N-1} > \alpha_1$.
   Hence $B_{\alpha_1}(1_a, D_a; \mathcal{C}_N) = \{1_a\}$ for all $a \in [N]$, forcing $\ln \mathrm{Cov}_{\alpha_1}^{\mathrm{prop}}(\mathcal{C}_N) \ge \ln N$. $\square$

### Complete Separation Map: Proper vs. Improper Pure-DP Learning

| Class $\mathcal{C}$ | Improper $\mathrm{PRDim}$ | Proper $\mathrm{PRDim}^{\mathrm{prop}}$ | Separation Mechanism |
|---|---|---|---|
| $\mathrm{POINT}_N$ | $\Theta(1)$ | $\ln N$ | Extremal gap $O(1)$ vs. $\ln|\mathcal{C}|$ (BKN'10/BNS'13; Theorem 3.2 with $d^*=1$) |
| $k$-Sparse $\binom{[N]}{k}$ | $\Theta(k)$ (Lemma 2.1 + VC) | $\Theta(k\log(N/k))$ | $\Theta(\log(N/k))$ multiplicative gap at any target improper cost $k$ |
| Infinite Forests / $\mathrm{POINT}_{\mathbb{N}}$ | $\le 11\ln 2 = O(1)$ *(uncountable $\mathcal{H}$ only!)* | $\infty$ (unlearnable) | Information-theoretic infinite-class dichotomy (Theorem 3.3(2); impossible for *countable* $\mathcal{H}$ by BNSV'15 Thm. 7.2) |
| $\mathcal{C}_N = \mathrm{POINT}_N \cup \mathcal{H}_1$ | $\Theta(\log\log N)$ | $\ln\ln|\mathcal{C}_N| + O(1)$ at $\alpha_2$, $\Theta(\log N)$ at $\alpha_1$ | Sharp universal $\ln\ln|\mathcal{C}|$ floor & exponential $\alpha$-phase transition (Theorems 3.3 & 3.5) |
| $\mathrm{THRESH}_N$, $\mathrm{IP}_d$, $\mathrm{PG}(2,q)$ | $\Theta(\log N)$, $\Theta(d)$, $\Theta(\log q)$ | $\Theta(\log N)$, $\Theta(d)$, $\Theta(\log q)$ | No gap (up to constants); improper already hits $\ln|\mathcal{C}|$ |

---

## 4. Brutal Self-Adversarial Audit

1. **Is Part 1 of Open Problem #5 solved?**
   **No — and we state this explicitly.** Qualitatively, Alon–Moran–Schefler–Yehudayoff (COLT 2024) characterized improper pure-DP learnability via finiteness of the fractional clique dimension. Quantitatively, finding a combinatorial dimension polynomially equivalent to $\mathrm{PRDim}(\mathcal{C})$ remains open and is strictly equivalent (Feldman–Xiao 2014/2015) to characterizing $R^{1\text{-way}}(M)$. Our Section 2 proves unconditional barriers explaining *why* no local, first-order, finite-forbidden-submatrix, or nested finite-family shattering parameter can work.
2. **Audit of Theorem 2.3 (High-Girth Barrier) — Exact Boundary:**
   Theorem 2.3 rules out (i) any *finite* list of forbidden submatrices characterizing $\mathrm{PRDim} \le k$ (for any $k \ge 11\ln 2$), (ii) any *nested finite-family* shattering dimension (covering $\mathrm{VC}$, $\mathrm{TD}$, and $\mathrm{LDim}$), and (iii) any *first-order/local* graph property (Theorem 2.4, even on finite classes). It does *not* rule out infinite forbidden families, thresholds $k < 11\ln 2$, or global LP-type graph invariants such as AMSY (2024)'s fractional clique dimension — which is precisely why AMSY (2024) is consistent with Theorem 2.3.
3. **Audit of Theorem 3.3 (Infinite-Class Dichotomy) — Edge Cases & Computability:**
   - *Duplicate concepts / points?* Factored out via distinct concepts and $\mathcal{X}_{\mathrm{eff}}$.
   - *Trivial case $d^* = 0$?* Explicitly handled ($|\mathcal{C}| = 2$, $|\mathcal{X}_{\mathrm{eff}}| = 1$, $\ln\mathrm{Cov}_\alpha^{\mathrm{prop}} = \ln 2$).
   - *Measurability on uncountable $\mathcal{C}$?* Every adversary event in Lemma 3.1 ($D = \frac{1}{2}\delta_{x_1} + \frac{1}{2}\delta_{x_2}$), the primal VC bound ($D = \mathrm{Unif}(S)$), and Lemma 3.2a ($D = \mathrm{Unif}(\{x_y\})$) depends on finitely many point evaluations, and Haussler's Packing Lemma is applied on finite subsets $F \subseteq \mathcal{X}_{\mathrm{eff}}$ pushing $\mu$ forward to a finite $\le 2^{|F|}$-atom space.
   - *Non-monotonicity of proper $\mathrm{PRDim}^{\mathrm{prop}}$?* $\mathrm{POINT}_N \subset \mathcal{C}_N$ has $\mathrm{PRDim}^{\mathrm{prop}}(\mathrm{POINT}_N) = \ln N \gg \ln\ln N = \mathrm{PRDim}^{\mathrm{prop}}(\mathcal{C}_N)$. We never invoke subset-monotonicity on $\mathrm{PRDim}^{\mathrm{prop}}$; Theorem 3.3 works directly on $\mathcal{C}$ itself.
   - *Computability of improper infinite learning?* By BNSV (2015, Theorem 7.2), improper pure-DP learning of $\mathrm{POINT}_{\mathbb{N}}$ is impossible over any *countable* hypothesis space (hence impossible for any algorithm with finitely described outputs). The infinite-class contrast with Theorem 3.3(2) is strictly information-theoretic (requiring uncountable $\{0,1\}^{\mathbb{N}}$).
4. **Audit of Theorem 3.4 (Proper Derandomization) — What Does Theorem 3.5 Say About the Slack $\eta > 0$?**
   Theorem 3.5 shows that $\mathrm{DRDim}^{\mathrm{prop}}$ and $\ln\mathrm{Cov}^{\mathrm{prop}}$ jump *together* across any $\alpha_1 < \alpha_2$, which rules out strengthening Theorem 3.4 to a *strictly tighter* accuracy $\alpha' < \alpha$ (such as bounding $\mathrm{DRDim}^{\mathrm{prop}}_{\alpha/2}$ by $O(\ln\mathrm{Cov}^{\mathrm{prop}}_\alpha)$). However, Theorem 3.5 does **not** separate $\mathrm{DRDim}^{\mathrm{prop}}_\alpha$ from $\ln\mathrm{Cov}^{\mathrm{prop}}_\alpha$ at the *exact same* $\alpha$. Whether $\eta = 0$ is achievable up to constant factors — i.e., whether $\mathrm{DRDim}^{\mathrm{prop}}_\alpha(\mathcal{C}) = O_\alpha(\ln\mathrm{Cov}^{\mathrm{prop}}_\alpha(\mathcal{C}))$ — remains an open question.
5. **Exact Remaining Bottleneck (Improper Pure-DP, Part 1):**
   Quantitatively characterizing $\mathrm{PRDim}(\mathcal{C}) = \Theta(R^{1\text{-way}}(\mathrm{EVAL}_{\mathcal{C}}))$ up to polynomial factors requires a *global*, non-local, asymmetric (row-vs.-column) combinatorial invariant of Boolean matrices that is invariant under column complementations and invariant up to an additive constant ($\pm \ln 2$) under row complementations, simultaneously capturing: (a) shattering ($\mathrm{VC}, \mathrm{LDim}$), (b) sparse incidence expansion ($\mathrm{PG}(2,q)$, $W(q)$, high-girth expanders), and (c) one-way directionality ($\mathrm{INDEX}_n$ vs. $\mathrm{INDEX}_n^T$), while remaining $O(1)$ on all complemented forests and $\mathrm{EQ}_N$.

---

## 5. Computational Verification Summary (`verify.py`)

All code is in [`verify.py`](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-05/verify.py) (executed via `uv run --with numpy --with scipy python3 verify.py`; exit code `0`, all assertions passed).

### Experiment 1: Improper & Proper $\ln \mathrm{Cov}_{0.25}$ Over the Full Simplex $\Delta(\mathcal{X})$ vs. Combinatorial Parameters

The `Cert(I/P)` column reports certification status explicitly for both improper (`I`) and proper (`P`) values: `Y` indicates certified exactness (within tolerance $10^{-4}$, either by exact MILP separation or by attaining the universal ceiling $\ln|\mathcal{C}|$); `LB` indicates a certified LP cutting-plane lower bound that was not MILP-certified optimal within the per-cut time limit.

| Concept Class | $|\mathcal{C}|\times|\mathcal{X}|$ | VC | $\text{VC}^*$ | LD | TD | Star | $\mathrm{rk}_{\mathbb{R}}$ | $\mathrm{rk}_{\mathbb{F}_2}$ | Girth | Imp $\ln\mathrm{Cov}$ | Prop $\ln\mathrm{Cov}$ | $\ln|\mathcal{C}|$ | Cert (I/P) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| Points $\mathrm{EQ}_4$ | $4\times 4$ | 1 | 1 | 1 | 1 | 3 | 4 | 4 | $\infty$ | 1.386 | 1.386 | 1.39 | Y/Y |
| Points $\mathrm{EQ}_6$ | $6\times 6$ | 1 | 1 | 1 | 1 | 5 | 6 | 6 | $\infty$ | 1.609 | 1.792 | 1.79 | Y/Y |
| $\mathrm{EQ}_6$ (1-row flip) | $6\times 6$ | 2 | 1 | 2 | 2 | 4 | 5 | 5 | $\infty$ | **1.792** | 1.792 | 1.79 | Y/Y |
| CompPoints $\overline{\mathrm{EQ}}_6$ | $6\times 6$ | 1 | 1 | 1 | 2 | 5 | 6 | 6 | 4 | 1.609 | 1.792 | 1.79 | Y/Y |
| Points $\mathrm{EQ}_8$ | $8\times 8$ | 1 | 1 | 1 | 1 | 7 | 8 | 8 | $\infty$ | $\ge$ 1.723 | 2.079 | 2.08 | LB/Y |
| CompPoints $\overline{\mathrm{EQ}}_8$ | $8\times 8$ | 1 | 1 | 1 | 2 | 7 | 8 | 8 | 4 | $\ge$ 1.723 | 2.079 | 2.08 | LB/Y |
| Thresholds $\mathrm{GT}_4$ | $4\times 4$ | 1 | 1 | 2 | 4 | 2 | 4 | 4 | 4 | 1.386 | 1.386 | 1.39 | Y/Y |
| Thresholds $\mathrm{GT}_6$ | $6\times 6$ | 1 | 1 | 2 | 6 | 2 | 6 | 6 | 4 | 1.792 | 1.792 | 1.79 | Y/Y |
| Thresholds $\mathrm{GT}_8$ | $8\times 8$ | 1 | 1 | 3 | 8 | 2 | 8 | 8 | 4 | 2.079 | 2.079 | 2.08 | Y/Y |
| Parities $\mathrm{IP}_2$ | $4\times 4$ | 2 | 2 | 2 | 2 | 2 | 3 | 2 | 6 | 1.386 | 1.386 | 1.39 | Y/Y |
| Parities $\mathrm{IP}_3$ | $8\times 8$ | 3 | 3 | 3 | 3 | 3 | 7 | 3 | 4 | 2.079 | 2.079 | 2.08 | Y/Y |
| Disjointness $\mathrm{DISJ}_2$ | $4\times 4$ | 2 | 2 | 2 | 3 | 2 | 4 | 4 | 4 | 1.386 | 1.386 | 1.39 | Y/Y |
| Disjointness $\mathrm{DISJ}_3$ | $8\times 8$ | 3 | 3 | 3 | 4 | 3 | 8 | 8 | 4 | 2.079 | 2.079 | 2.08 | Y/Y |
| $\mathrm{INDEX}_4$ | $16\times 4$ | 4 | 2 | 4 | 4 | 4 | 4 | 4 | 4 | 2.079 | 2.079 | 2.77 | Y/Y |
| $\mathrm{INDEX}_5$ | $32\times 5$ | 5 | 2 | 5 | – | – | 5 | 5 | 4 | 2.079 | 2.079 | 3.47 | Y/Y |
| Forest Path $P_{12}$ | $6\times 6$ | 2 | 2 | 2 | 2 | 3 | 6 | 6 | $\infty$ | 1.792 | 1.792 | 1.79 | Y/Y |
| Forest Path $P_{16}$ | $8\times 8$ | 2 | 2 | 2 | 2 | 5 | 8 | 8 | $\infty$ | $\ge$ 1.946 | 2.079 | 2.08 | LB/Y |
| Forest Tree $8\times 7$ | $8\times 7$ | 2 | 2 | 2 | 2 | 5 | 7 | 7 | $\infty$ | $\ge$ 1.995 | 2.079 | 2.08 | LB/Y |
| 2-Sparse $\binom{[6]}{2}$ | $15\times 6$ | 2 | 2 | 2 | 2 | 4 | 6 | 5 | 6 | **2.037** | **2.708** | 2.71 | Y/Y |
| Projective Plane $\mathrm{PG}(2,2)$ | $7\times 7$ | 2 | 2 | 2 | 2 | 3 | 7 | 4 | 6 | 1.946 | 1.946 | 1.95 | Y/Y |

Key confirmations: (1) **Complementation precision**: global/column complementation ($\mathrm{EQ}_6$ vs. $\overline{\mathrm{EQ}}_6$, both certified $1.609$) is exact, while single-row complementation (`EQ_6 (1-row flip)`) shifts certified $\ln\mathrm{Cov}_{0.25}$ by $+0.1823 \le \ln 2$ (from $\ln 5 = 1.6094$ to $\ln 6 = 1.7918$); (2) **Lemma 3.1 (non-vacuous)**: pairwise column separation $\Pr_{c'\sim\mu^*}[c'(x_1) \neq c'(x_2)] \ge e^{-k'}$ is verified directly on the optimal proper cover $\mu^*$ for every class; (3) **Parseval Dual-VC bound (Lemma 3.2a)**: $d^* \le e^{k'}/(1-2\alpha)^2$ holds on every class.

### Experiments 2 & 3: Algebraic & Greedy High-Girth Expanders (All Dimensions Directly Computed, Exact Assumption-Free EML)

All girths, $K_{2,2}$-freeness checks, and exact dimensions ($\mathrm{VC}=\mathrm{VC}^*=\mathrm{LD}=\mathrm{TD}=2$) are computed directly without hard-coding. The EML lower bound optimizes the exact bipartite Expander Mixing Lemma (with orthogonal-projection factor $\sqrt{\ell(1-\ell/n)s(1-s/n)}$) over all $s \in \{0, \dots, n\}$ without any asymptotic assumption on $d/n$:

- **Projective Planes $\mathrm{PG}(2,q)$ (exact girth 6, $\mathrm{VC}=\mathrm{VC}^*=\mathrm{LD}=\mathrm{TD}=2$):**
  - $\mathrm{PG}(2,2)$ ($7\times 7, \lambda_2 = 1.41$): exact MILP dual LB $= 1.946$ ($\max\text{cov} = 1/7$), exact EML LB $= 1.261$ ($\ell \le 1.98$).
  - $\mathrm{PG}(2,3)$ ($13\times 13, \lambda_2 = 1.73$): exact MILP dual LB $= 1.872$ ($\max\text{cov} = 2/13$), exact EML LB $= 1.675$ ($\ell \le 2.44$).
  - $\mathrm{PG}(2,5)$ ($31\times 31, \lambda_2 = 2.24$): exact MILP dual LB $= \mathbf{2.741}$ ($\max\text{cov} = 2/31$), exact EML LB $= 2.340$ ($\ell \le 2.99$).
  - $\mathrm{PG}(2,7)$ ($57\times 57, \lambda_2 = 2.65$): exact EML LB $= \mathbf{2.733}$ ($\ell \le 3.71$).
  - $\mathrm{PG}(2,11)$ ($133\times 133, \lambda_2 = 3.32$): exact EML LB $= \mathbf{3.276}$ ($\ell \le 5.02$, growing as $\ln q$).
- **Symplectic Generalized Quadrangles $W(q)$ (exact girth 8, $\mathrm{VC}=\mathrm{VC}^*=\mathrm{LD}=\mathrm{TD}=2$):**
  - $W(2)$ ($15\times 15, \lambda_2 = 2.00$): exact MILP dual LB $= \mathbf{2.015}$ ($\max\text{cov} = 2/15$), exact EML LB $= 1.383$ ($\ell \le 3.76$).
  - $W(3)$ ($40\times 40, \lambda_2 = 2.45$): exact MILP dual LB $= \mathbf{2.079}$ ($\max\text{cov} = 5/40$), exact EML LB $= 1.784$ ($\ell \le 6.72$).
  - $W(5)$ ($156\times 156, \lambda_2 = 3.16$): exact EML LB $= \mathbf{2.291}$ ($\ell \le 15.79$, growing as $\ln q$).
- **Greedy High-Girth Graphs (exact girth $8$ and $10$, directly verified $\mathrm{VC}=\mathrm{VC}^*=\mathrm{LD}=\mathrm{TD}=2$):**
  - $n=30$, girth $8$: exact MILP dual LB $= 1.455$ ($\max\text{cov} = 7/30$).
  - $n=50$, girth $8$: exact MILP dual LB $= 1.514$ ($\max\text{cov} = 11/50$).
  - $n=60$, **girth $10$**: exact MILP dual LB $= 1.455$ ($\max\text{cov} = 14/60$).

### Experiment 4: Augmented Point Class $\mathcal{C}_N = \mathrm{POINT}_N \cup \mathcal{H}_1$ ($\alpha_1 = 0.05$ vs. $\alpha_2 = 0.35$) & Non-Vacuous Haussler Bound

| $N$ | $|\mathcal{C}_N|$ | $|\mathcal{H}_1|$ ($p=0.12$) | $\mathrm{DRDim}^{\mathrm{prop}}_{0.35}(\mathcal{C}_N) \le$ | $\mathcal{H}_1$-Isolation LB at $0.35$ | $\ln \mathrm{Cov}^{\mathrm{prop}}_{0.05}(\mathcal{C}_N) \ge$ | $\ln\ln|\mathcal{C}_N|$ | Haussler LB on $\mathrm{POINT}_N$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 100 | 248 | 148 | 4.997 | $\ge 3.604$ *(LP LB: $4.990$)* | 4.605 *(LP LB: $5.509$)* | 1.707 | $+1.219$ |
| 250 | 427 | 177 | 5.176 | **$\ge 5.170$** ($c_{\max}=1$) | 5.521 | 1.801 | $+2.135$ |
| 500 | 699 | 199 | 5.293 | **$\ge 5.288$** ($c_{\max}=1$) | 6.215 | 1.879 | $+2.828$ |
| 1000 | 1222 | 222 | 5.403 | **$\ge 5.398$** ($c_{\max}=1$) | 6.908 | 1.961 | $+3.521$ |
| 2000 | 2244 | 244 | **5.497** | **$\ge 5.493$** ($c_{\max}=1$) | **7.601** | 2.043 | $+4.215$ |

At every $N \ge 250$, the balanced adversary family $\{D_t\}$ achieves exact singleton isolation ($c_{\max} = 1$), pinning $\ln\mathrm{Cov}_{0.35}^{\mathrm{prop}}(\mathcal{C}_N)$ within $[ \ln(|\mathcal{H}_1|-1),\, \ln|\mathcal{H}_1| ]$ (width $< 0.006$), while $\ln\mathrm{Cov}_{0.05}^{\mathrm{prop}}(\mathcal{C}_N)$ grows as $\ln N$. Meanwhile, Haussler's Dual-VC bound (Theorem 3.2) is verified non-vacuously ($+1.219$ to $+4.215 > 0$) on $\mathrm{POINT}_N$.

### Experiment 5: Exhaustive Verification of Parseval Dual-VC Counting Bound (Lemma 3.2a) & Eluder Dimension

- **Parseval counting bound $\max_h |\{i \in [m] : \mathrm{err}_{\mathrm{Unif}, c_i}(h) \le \alpha\}| \le \lfloor (1-2\alpha)^{-2} \rfloor$:** exhaustively verified over all $256$ Boolean hypotheses ($m = 3$) and all $65{,}536$ Boolean hypotheses ($m = 4$):
  - $m = 3$: $\alpha=0.10 \to 1 \le 1$, $\alpha=0.25 \to 3 \le 4$, $\alpha=0.30 \to 3 \le 6$, $\alpha=0.35 \to 3 \le 11$, $\alpha=0.40 \to 3 \le 25$.
  - $m = 4$: $\alpha=0.10 \to 1 \le 1$, $\alpha=0.25 \to 3 \le 4$, $\alpha=0.30 \to 3 \le 6$, $\alpha=0.35 \to 4 \le 11$, $\alpha=0.40 \to 4 \le 25$.
- **Exact Eluder dimension of $\mathrm{POINT}_N$:** verified $\mathrm{Eluder}(\mathrm{POINT}_N) = N - 1$ for $N = 3, 4, 5, 6$ ($2, 3, 4, 5$).

---

## References

- Alon, N., Moran, S., Schefler, H., & Yehudayoff, A. (2024). *A Unified Characterization of Private Learnability via Graph Theory*. COLT 2024, arXiv:2304.03996.
- Beimel, A., Kasiviswanathan, S. P., & Nissim, K. (2010). *Bounds on the Sample Complexity for Private Learning and Private Data Release*. TCC 2010.
- Beimel, A., Nissim, K., & Stemmer, U. (2013/2019). *Characterizing the Sample Complexity of Pure Private Learners*. JMLR 20(146):1–33 (2019).
- Bun, M., Nissim, K., Stemmer, U., & Vadhan, S. (2015). *Differentially Private Release and Learning of Threshold Functions*. FOCS 2015, arXiv:1504.07553.
- Chvátal, V. (1979). *The Tail of the Hypergeometric Distribution*. Discrete Mathematics 25(3):285–287.
- Esperet, L., Harms, N., & Kupavskii, A. (2022). *Sketching Distances in Monotone Graph Classes*. RANDOM 2022, arXiv:2202.09253.
- Feldman, V., & Xiao, D. (2014/2015). *Sample Complexity Bounds on Differentially Private Learning via Communication Complexity*. COLT 2014 / SIAM J. Comput. 44(6):1740–1764, arXiv:1402.6278.
- Hambardzumyan, L., Hatami, H., & Hatami, P. (2022). *Dimension-Free Bounds and Structural Results in Communication Complexity*. Israel J. Math.
- Hanf, W. (1965). *Model-Theoretic Methods in the Study of Elementary Logic*. In *The Theory of Models*, pp. 132–145. (See also Libkin, L., *Elements of Finite Model Theory*, Springer 2004, Theorem 4.12.)
- Harms, N., Wild, S., & Zamaraev, V. (2022). *Randomized Communication and Implicit Graph Representations*. STOC 2022, arXiv:2111.03639.
- Haussler, D. (1995). *Sphere Packing Numbers for Subsets of the Boolean $n$-Cube with Bounded Vapnik–Chervonenkis Dimension*. J. Combin. Theory Ser. A 69(2):217–232.
- Lubotzky, A., Phillips, R., & Sarnak, P. (1988). *Ramanujan Graphs*. Combinatorica 8(3):261–277.
