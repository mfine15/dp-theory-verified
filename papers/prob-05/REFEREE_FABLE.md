# Referee report: Open Problem #5 (pure-DP PAC characterization; proper vs. improper)

**Verdict: MINOR REVISION** on correctness. Every numbered theorem (2.2–2.5, 3.2–3.5) is true. I found no counterexample to any of them, and every gap I found closes in a few lines (repairs below).

Two qualifications:

- **Open Problem #5 is not solved.** The improper half is a set of barriers plus a restatement of Feldman–Xiao. The document's own verdict line says this; some of its prose does not.
- **The literature treatment must be rewritten.** It omits a published combinatorial characterization of pure-DP learnability (Alon–Moran–Schefler–Yehudayoff, COLT 2024). It also presents several known facts as new. For a STOC/FOCS/COLT submission this matters more than the proof gaps.

The strongest new content is Section 3 (Theorems 3.2–3.5).

---

## 1. Soundness table

| Statement | Status | Comment |
|---|---|---|
| Prop. 1.1(1) LP collapse | **False for β near 1**, true for β ≤ e^{-1/e} ≈ 0.692 | See B1. Only β = 1/4 and small β are used. |
| Prop. 1.1(2) | Holds | |
| Prop. 1.1(3) | Holds; **proof sketch incomplete** for α ∈ [1/3, 1/2) | See B2. |
| Prop. 1.1(4) | Holds | |
| Failure table | Two wrong entries | See B8. |
| Lemma 2.1(1) forests, 11 ln 2 | **Holds** | Covers arbitrary row and column complementation. |
| Lemma 2.1(2) arboricity | **Holds** | Error 1/8 gives only Pr ≥ 1/2 by Markov, so O(1) repetition is needed for β = 1/4. The O(a) absorbs it. |
| Theorem 2.2 high girth and large PRDim | **Holds** | All constants rechecked. |
| Theorem 2.3(1) | **Holds** | One false justification that is not needed (B3). |
| Theorem 2.3(2) | **Holds** | Uses f₂(m₀) where max_{m<m₀} f₂(m) is needed. Does not literally cover LDim (B4). |
| Theorem 2.4 | **Holds**, proof terse | Compares an infinite tree with finite graphs; finite version needs an added step (B5). |
| Theorem 2.5 | **Holds**, but is a restatement of Feldman–Xiao | Misses that BPP^{0,1-way} = BPP^0 (B6). |
| Lemma 3.1, Theorem 3.2 | **Hold** | Haussler, Sauer–Shelah and arithmetic are correct. |
| Theorem 3.3(1) floor | **Holds**, with a far-from-optimal constant | Coefficient 1 − H₂(α) improves to **1** (Section 3). |
| Theorem 3.3(2) finite iff properly learnable | **Holds** | Including uncountable classes. |
| Theorem 3.3(3) sharpness | **Holds** | The summary's "up to additive constants" is not proved in the text but is true (B7). |
| Theorem 3.4 derandomization | **Holds after a repair** | Minimax gives a *randomized* selector, not a map (G1). The claim that slack is "unavoidable" is unproved (G2). |
| Theorem 3.5 phase transition | **Holds** | Exact constant weight makes the lower bound clean. |

---

## 2. Line-by-line audit

### Lemma 2.1: does it cover every concept of a complemented forest?
Yes. For a message (u, v, b), Bob's hypothesis is

h(x) = 1[u = h₁(x) or (p(x) ≠ ⊥₂ and v = h₂(p(x)))] ⊕ b ⊕ s_x.

The column bits s_x are known to Bob and the row bit r_c is the 11th message bit. For each coin there are at most 2¹¹ hypotheses. For every c:

- Edges are never misclassified, because (c,x) ∈ E iff x = p(c) or c = p(x).
- A non-edge errs with probability at most 2⁻⁵ + 2⁻⁵ = 1/16.
- Hence E[err_{D,c}] ≤ 1/16 for every D, and Markov gives Pr[err ≤ 1/4] ≥ 3/4.

Roots (p(c) = ⊥₁) and infinite components cause no problem.

### Theorem 2.2: girth versus degree versus PRDim
The parameters are consistent with the Moore bound. With d = N^{1/(2k)} and girth ≥ 2k, d^{k−1} < N. At k = ⌊√log₂N⌋:

- d = 2^{(1/2+o(1))√log₂N}, so d is superpolylogarithmic, not constant.
- ln Cov_{1/8} ≥ ln(d/202) = Ω(√log N), because the bound is **log of the degree**. This is exactly where √log N comes from.

Steps checked:

- *Short cycles.* E[#cycles of length ≤ 2k−2] ≤ Σ d^{2ℓ}/(2ℓ) < d^{2k−2} ≤ N^{1−1/k}. ✓
- *Degrees.* The lower tail is e^{−d/18}; the upper tail is smaller. ✓
- *Small covers.* ½ ln(3/2) − 1/6 = 0.036066 > 0.036. ✓ The maximum of 100 ln(ed/100)/d over d ≥ 200 is 0.8466, at d = 200, so the exponent is at least 2.753N, which beats 2^N subsets. ✓
- *Alteration.* Only concept vertices are deleted, so surviving neighborhoods are unchanged. This is needed and correctly done. ✓
- *Adversary.* Both cases (|S| > N/3 and |S| ≤ N/3) are correct against an **arbitrary** h. ✓
- *Dimensions.* Girth ≥ 6 gives no K_{2,2}, so VC, VC*, LDim, LDim* and TD are all ≤ 2. ✓

The side conditions hold only from roughly log₂N ≥ 230 at k = √log₂N, so the theorem is purely asymptotic.

*Simplification.* The LPS graphs already cited in Theorem 2.4, taken with degree 2^{Θ(√log N)}, have girth Θ(√log N) and λ ≤ 2√(d−1). They give Theorem 2.2 explicitly in a few lines.

### Theorem 2.3: do finite forbidden lists really fail?
Yes. If PRDim ≤ k implies avoiding 𝓕, each F ∈ 𝓕 has PRDim(F) > k ≥ 11 ln 2, so by Lemma 2.1 no F is a complemented forest. Every submatrix of 𝒞_N with rows + columns < girth *is* a forest, so 𝒞_N avoids 𝓕 while PRDim(𝒞_N) exceeds B.

The scope should be stated plainly. It says nothing about **infinite** forbidden families (one always exists, because improper PRDim is monotone under submatrices), about families allowed to depend on k *and* grow with the class, or about thresholds k < 11 ln 2.

### Theorem 3.3: the critical check
**Why is the floor ln ln|𝒞| and not ln|𝒞|?** The tempting argument is: "put mass 1 on a witness x with c(x) ≠ c′(x), so nothing else covers c, so any cover has size |𝒞|." This is wrong. Under D = δ_x, concept c is covered by **every** h ∈ 𝒞 with h(x) = c(x), not only by c. The witness argument separates one pair at a time. It does not isolate c from all other concepts at once.

- *POINT_N.* Under δ_{x_i} with label 1, only c_i is correct, so ln|𝒞| is the truth **for this class**. Infinite POINT is therefore not properly learnable, consistent with the theorem.
- *POINT_N ∪ 𝓗₁.* The extra O(log N) concepts of 𝓗₁ are legal proper outputs that take the value 1 at x_i. They cover all N points at α₂, so ln|𝒞| is false in general. Proper PRDim is **not monotone** under taking subclasses, and the document handles this correctly.
- *Near-identical concepts.* Infinitely many concepts agreeing except on a few points gives no counterexample. Lemma 3.1 uses D = ½δ_{x₁} + ½δ_{x₂}, which ignores the agreement region.

**Can an infinite class have a finite proper cover value?** No. The proof is correct:

1. Lemma 3.1: effective columns are pairwise δ-separated in L₁(μ), where δ = e^{−k′}.
2. VC(𝒞) ≤ k′/((1−H₂(α)) ln 2), by averaging over a shattered set. Assouad then makes d* finite.
3. Haussler bounds |F| uniformly over finite F ⊆ 𝒳_eff, so 𝒳_eff is finite, so |𝒞| ≤ 2^{|𝒳_eff|} is finite.

Step 2 cannot be dropped for uncountable 𝒞, since an infinite Rademacher-type family is also separated in L₁(μ). Every event used depends on finitely many evaluations, so measurability is fine. Haussler for a general finite measure follows by rational approximation.

The edge case d* = 0 (|𝒳_eff| = 1, |𝒞| = 2) is excluded from Theorem 3.2 but not from Theorem 3.3. It is trivial; please say so.

*Short proof for countable 𝒞.* If 𝒞 is countable, μ is atomic, so some finite 𝓗₀ ⊆ 𝒞 has μ(𝓗₀) > 1 − δ. It meets every ball B_α(c,D), so it is a finite deterministic proper cover. By the Lemma 3.1 argument 𝓗₀ separates 𝒳_eff, so |𝒳_eff| ≤ 2^{|𝓗₀|} and |𝒞| < ∞. The truncation step is the one used by Bun–Nissim–Stemmer–Vadhan (Theorem 7.2), who should be cited.

### Theorem 3.5
- *Choice of p.* p lies strictly between α₁/(1−α₁) and α′/(1−α′). ✓
- *Upper bound.* |S_a| and the pair counts are binomial for fixed a and x, and w(w−1)/(N(N−1)) < (w/N)². ✓ The three cases for D(a) are exhaustive. ✓ (The choice of γ uses p where w/N ≥ p appears; fine for N ≥ N₀.)
- *Lower bound.* Any h with h(a) = 0 errs by at least α₁ + ε. Any h_t with h_t(a) = 1 errs by exactly (1−α₁−ε)(w−1)/(N−1) > α₁. So N balls are distinct singletons and Cov ≥ N. ✓
- *Θ(log log N) at α₂.* The lower bound follows from Theorem 3.3. ✓

---

## 3. A strengthening the authors should adopt

**The coefficient 1 − H₂(α) in Theorem 3.3 is an artifact of using Assouad.** At α = 0.25 it is 0.19 and at α = 0.35 it is 0.07, so the claimed "sharpness up to a constant factor" hides a factor of 5 to 15. Bounding d* directly removes it.

**Claim.** d* ≤ e^{k′}/(1−2α)².

*Proof.* Let c₁,…,c_{d*} be shattered by 𝒳, and let {x_y : y ∈ {0,1}^{d*}} satisfy c_i(x_y) = y_i. Take D uniform on these 2^{d*} points. If err_{D,c_i}(h) ≤ α, then h, viewed as a ±1 function on the cube, has correlation at least 1 − 2α with the i-th coordinate character. By Parseval, each h does this for at most (1−2α)^{−2} indices i. Averaging over h ∼ μ gives d*·e^{−k′} ≤ Σ_i μ(B_α(c_i,D)) ≤ (1−2α)^{−2}. ∎

Combining with Theorem 3.2 and d = O_α(k′), for **every** fixed α < 1/2:

ln Cov_α^prop(𝒞) ≥ ln ln|𝒞| − 2 ln ln ln|𝒞| − O_α(1).

Consequences:

- The floor matches the upper bound for 𝒞_N to leading order, with constant 1.
- The factor in Theorem 3.4 becomes **2 + o(1)**, uniformly in α, in place of 1 + 1/(1−H₂(α)).

I checked the counting bound by brute force over all Boolean h for d* = 3, 4 and α ∈ {0.1, 0.25, 0.3, 0.35, 0.4}.

---

## 4. Gaps, errors and required fixes

### Proof gaps
- **G1 (Theorem 3.4).** Von Neumann's theorem gives Alice a *mixed* strategy, not a deterministic map 𝓗 ↦ h_{c,𝓗}. *Repair:* use a distribution q_{c,𝓗} ∈ Δ(𝓗) and set Z_t(x) = Pr_{h∼q_{c,𝓗_t}}[h(x) ≠ c(x)] ∈ [0,1]. Hoeffding applies unchanged. Averaging over D, t and h then yields some h ∈ 𝓗_t with error ≤ α + η. The conclusion is unaffected.
- **G2 (Audit item 4).** "The arbitrary slack η > 0 is sharp and structurally unavoidable" does not follow from Theorem 3.5. That theorem shows DRDim^prop and PRDim^prop jump *together* between two accuracies. It gives no class with DRDim_α^prop ≫ PRDim_α^prop at the same α. Delete the claim or pose it as a question.

### Errors in statements and supporting text
- **B1 (Prop. 1.1(1)).** The bound ln⌈M ln(1/β)⌉ ≤ ln M + ln ln(1/β) + 1 fails when M ln(1/β) < 1/e. Example: M = 1, β = 0.9 gives 0 ≤ −1.25. Restrict to β ≤ 1/2.
- **B2 (Prop. 1.1(3)).** The sketch uses ¾α + ¼ < ½, which needs α < 1/3. For larger α, first reduce β using part (1).
- **B3 (Theorem 2.3 proof).** "PRDim is invariant under … complementations" is false for **row** complementations; the truth is invariance up to + ln 2. The authors' own solver gives ln Cov_{1/4} = 1.609 for EQ₆ and 1.792 after complementing one row, both certified. The proof only needs Lemma 2.1, which treats complemented forests directly, so delete the sentence. Section 4 item 5 and the Before/After table also call the target parameter "complementation-invariant"; this should read "invariant up to an additive constant."
- **B4 (Theorem 2.3(2)).** LDim is not a single-template dimension. {LDim ≥ m} is defined by a finite *family* of templates. The same proof works for nested finite families 𝓦_m; state it that way if Littlestone is to be covered.
- **B5 (Theorem 2.4).** The finite graphs are compared with an *infinite* tree. Finite forests have leaves, so a reader may suspect the barrier disappears for finite classes. It does not: let F be many disjoint copies of a deep truncated d-regular tree and compare F with F ⊔ G_{N,d}. All ball counts agree up to any threshold, F is a forest, and PRDim(F ⊔ G) ≥ PRDim(G). Please include this, cite the threshold form of Hanf's theorem, and note that the LPS construction needs p ≡ 1 (mod 4), not just p ≥ 3.
- **B6 (Theorem 2.5).** A cost-c two-way public-coin protocol can be simulated one-way with at most 2^c bits, so **BPP^{0,1-way} = BPP^0**. The constant-cost question is the standard one, not a separate one-way question. "Strictly harder than resolving BPP^{0,1-way}" is unsupported.
- **B7 (Sharpness).** The summary says "up to additive constants"; the body proves only a constant factor. The stronger form is true for a typical 𝓗₁. With D_t = ½Unif(h_t^{-1}(1)) + ½Unif(h_t^{-1}(0)), every concept other than h_t has error ½ − o(1) > α, so Cov ≥ |𝓗₁| − 1 = Ω_α(log N). Add this.
- **B8 (Failure table).** The eluder dimension of POINT_N on N points is N − 1, not N (brute force for N = 3, 4, 5 gives 2, 3, 4). The arboricity of the complement of POINT_N is about N/2, not N. Neither changes a conclusion.

### Missing hypothesis: improper learning of infinite classes
The document repeatedly says improper pure-DP "succeeds on infinite classes" such as POINT_ℕ and infinite forests. This is true only if the learner may output from an **uncountable** hypothesis space; the product measure in Lemma 2.1 does this implicitly.

Bun–Nissim–Stemmer–Vadhan (2015, Theorem 7.2) prove that for an infinite domain and any **countable** hypothesis class, no pure-DP learner for point functions exists, even improper. They note that consequently no *algorithm* (with finitely described outputs) learns POINT over an infinite domain. So the infinite-class contrast between proper and improper learning is information-theoretic only. This caveat must appear beside Theorem 3.3(2) and in the separation map.

---

## 5. `verify.py`

Runs to completion with exit code 0 in about 63 s. It needs numpy and scipy, which the system Python lacks; I used `uv run --with numpy --with scipy`. All numbers in SOLUTION.md match the output. However:

1. **The "Exact" label is too strong.** The script's own `Cert` column shows `~` (uncertified) for the improper value of 7 classes, and SOLUTION.md drops that column. GT₈, IP₃ and DISJ₃ are still exact, because they equal the trivial upper bound ln|𝒞|. EQ₈, its complement, Path P₁₆ and the 8×7 tree are only lower bounds. With a longer time limit and more cuts the tree value rises from 1.992 to **1.995**, so the published "exact" value is not the optimum. The cut tolerance (10⁻³ in the LP value) also allows errors of up to about 0.008 in ln Cov.
2. **The Haussler assertion is vacuous.** "Dual-VC lower bound verified on every class" asserts prop_ln ≥ a *negative* number in every case I evaluated (−1.3 to −1.9). It tests nothing at these sizes.
3. **Hard-coded values.** For larger instances the girth, VC, VC* and LDim columns in Experiment 2 are literals, as is "VC<=2 LD<=2" in Experiment 3. They are correct by the K_{2,2}-free argument but are not computed.
4. **EML column.** The formula assumes d/n < 1/12, which fails for every PG(2,q) listed. Redoing the optimization over |S| without that assumption confirms the reported bounds for q ≥ 3 and improves them (PG(2,7): 2.67 instead of 1.56; PG(2,11): 3.24 instead of 1.92; W(5): 2.18 instead of 0.63). For PG(2,2) the coded value 0.852 slightly exceeds the justified 0.832; the MILP value covers that case.
5. Experiment 4 tests the construction of Theorem 3.5 properly. At N = 100 the proper value at α = 0.35 is 4.990 = ln 147, consistent with B7.

None of this affects a theorem, since no proof depends on the code.

---

## 6. Novelty

| Item | Assessment |
|---|---|
| Combinatorial characterization of pure DP | **Major omission.** Alon–Moran–Schefler–Yehudayoff, *A Unified Characterization of Private Learnability via Graph Theory* (COLT 2024, arXiv 2304.03996): a class is pure-DP learnable **iff its fractional clique dimension is finite**. This is the closest existing answer to part 1 of the problem. It does not contradict Theorem 2.3, because it is a global LP-type quantity, and it is qualitative: they leave quantitative dependence open. It must be discussed, and the claims about what is known must be adjusted. |
| LDim = 2 with PRDim = Θ(log q) on PG(2,q) | **Known.** Feldman–Xiao prove it for lines in ℤ_p², which is essentially the same class. SOLUTION.md lists it under "After (This Work)". |
| PRDim = Θ(R^{1-way}); Theorem 2.5 | **Known** (Feldman–Xiao). |
| Lemma 2.1 | **Essentially known.** Constant-size adjacency sketches for bounded arboricity appear in Harms's and Harms–Wild–Zamaraev's work. Esperet–Harms–Kupavskii (2022, Theorem 1.1) prove O(k) for arboricity k, and tightness for monotone classes. Complementation and explicit constants are minor additions. |
| Theorem 2.2 | Standard alteration plus a counting bound. I did not find this exact statement; the ingredients are routine. |
| Theorems 2.3 and 2.4 | I found no prior statement for PRDim. Useful, but short consequences of Lemma 2.1 plus high-girth expanders. |
| POINT_N proper vs. improper gap | **Known** (Beimel et al.; Beimel–Nissim–Stemmer), and credited. |
| Theorem 3.2 (dual VC) | **Appears new.** Clean and useful. |
| Theorem 3.3 (log log floor, dichotomy) | **Appears new** as a general statement. The countable case follows quickly from the Bun et al. truncation idea. |
| Theorem 3.4 | Newman-style derandomization is in Beimel–Nissim–Stemmer (DRepDim = O(RepDim + ln d)). Absorbing the overhead through the log log floor **appears new**. |
| Theorem 3.5 | **Appears new** as a quantitative theorem. Beimel–Nissim–Stemmer §6.2 already observes that accuracy boosting breaks for a restricted hypothesis class and that α-dependence is necessary there. Cite this as the motivation. |

"Appears new" means I did not find it in targeted searches. It is not a guarantee. I read the relevant passages of Feldman–Xiao, Beimel–Nissim–Stemmer 2019, Bun et al. 2015, Alon et al. 2024 and Esperet et al. 2022. I did not read Hambardzumyan–Hatami–Hatami, Harms–Wild–Zamaraev or the 2024–26 BPP^0 papers in full, so a precursor to Theorems 2.2–2.4 there cannot be excluded.

---

## 7. Required changes, in priority order

1. Discuss Alon–Moran–Schefler–Yehudayoff 2024. Credit Feldman–Xiao for the LDim separation and Esperet–Harms–Kupavskii / Harms–Wild–Zamaraev for the arboricity bound.
2. Add the uncountable-hypothesis caveat (Bun et al., Theorem 7.2) to every claim about improper learning of infinite classes.
3. Repair the minimax step in Theorem 3.4 (G1) and remove the unproved "unavoidable slack" claim (G2).
4. Adopt the Parseval bound, which makes the floor's coefficient 1.
5. Fix B1–B8.
6. Relabel uncertified numerical values, and remove or replace the vacuous assertion.
7. Reframe the contribution: lead with the proper-learning results, and present Section 2 as short barrier observations.

---

## Sources

- Feldman, Xiao. arXiv [1402.6278](https://arxiv.org/abs/1402.6278)
- Beimel, Nissim, Stemmer. [JMLR 20 (2019)](https://www.jmlr.org/papers/v20/18-269.html)
- Bun, Nissim, Stemmer, Vadhan. arXiv [1504.07553](https://arxiv.org/abs/1504.07553)
- Alon, Moran, Schefler, Yehudayoff. arXiv [2304.03996](https://arxiv.org/abs/2304.03996)
- Esperet, Harms, Kupavskii. arXiv [2202.09253](https://arxiv.org/abs/2202.09253)
- Harms, Wild, Zamaraev. arXiv [2111.03639](https://arxiv.org/abs/2111.03639)
- Dharangutte, Sanyal (Oct. 2026; approximate DP, no overlap found). arXiv [2610.41980](https://arxiv.org/abs/2610.41980)
