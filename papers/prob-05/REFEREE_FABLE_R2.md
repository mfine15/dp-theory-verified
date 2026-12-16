# Round-2 referee report: Open Problem #5

**Verdict: MINOR REVISION.**

- **Correctness.** Every numbered theorem is true. The Parseval strengthening (Lemma 3.2a, constant 1 in Theorem 3.3(1), factor 2 + o(1) in Theorem 3.4) is correct as used. The finite-vs.-finite Hanf argument works after two small repairs.
- **Round-1 items.** G1, G2, B1, B2, B3, B6, B7 and B8 are fixed. B4, B5 and the vacuous-assertion item are only partly fixed.
- **What remains.** Five required fixes (R1–R5), each a few lines. None changes a theorem's conclusion. Two of them (R1, R2) correct statements that are false as written.

Two of the remaining defects trace back to my own Round-1 suggestions: the truncated-tree forest for B5, and the remark that nested finite families cover Littlestone dimension. I did not check either closely enough then.

---

## 1. Required fixes

### R1. Theorem 2.3(2) does not "literally encompass" VC and LDim (B4, partly fixed)

The theorem as stated is true. The claim that its `Dim_W` covers VC, TD and LDim is false, for two separate reasons.

**(a) Row complementation.** The relation ⊑ allows arbitrary row complementations, and VC and LDim are not invariant under them. Take 𝒲₂ to be the full 4×2 cube, the VC template. Then 𝒲₂ ⊑ EQ₆, so Dim_𝒲(EQ₆) ≥ 2, while VC(EQ₆) = LDim(EQ₆) = 1. The document's own table shows this: one row flip takes both VC and LD from 1 to 2. I confirmed it by brute force over all row flips.

**(b) Repeated tree labels.** A Littlestone tree may use the same point at several nodes. INDEX₂ is 4×2 with LDim = 2, but no 4×3 matrix is a submatrix of it. So the family of 2^m × (2^m − 1) matrices misses it.

*Repair.*
- State part 2 for plain containment A ≤ B (submatrix up to row and column permutations), and remark that it also holds for ⊑.
- For LDim, let 𝒲_m be all matrices with 2^m rows and **at most** 2^m − 1 columns that realize a depth-m tree whose nodes are labelled by columns. This family is still finite and nested.
- The proof is unchanged. If W ≤ M_{𝒞_N}, then W is a forest matrix, so PRDim(W) ≤ C₀.

The Executive Summary (B.3), the Before/After table and Audit item 2 rely on this coverage claim. They become correct once the repair is made.

### R2. Theorem 2.4: the forest F is not a concept class, and the citation is wrong (B5, partly fixed)

**(a) Duplicate concepts.** Section 1 assumes distinct concepts. T_{d,2r} is rooted in 𝒞 and has even depth, so its leaves are concepts, and the d − 1 leaves under a common parent have identical rows. For d = 3 and depth 4, only 19 of the 31 rows are distinct. F and H are therefore not concept classes in the document's sense, while the theorem is about concept classes.

*Repair.* Use T_{d,2r+1} for the trees rooted in 𝒞 and keep T′_{d,2r} for the trees rooted in 𝒳.
- All leaves are then points, and every concept has degree d ≥ 3.
- Two concepts in a forest share at most one point, so all rows are distinct. I checked d = 3, depth 5: 31 of 31 rows are distinct.
- The radius-r balls at the roots and the maximum degree are unchanged, so the Hanf argument carries over.
- Duplicate *points* remain. They are allowed, since the document handles them through 𝒳_eff.

**(b) Wrong theorem number.** Libkin's Theorem 4.12 is the **non-threshold** form: FO queries are Hanf-local, with radius at most (3^k − 1)/2. It needs exactly equal ball counts and does not apply here, because F and H have different sizes. The threshold form for bounded degree is **Theorem 4.24**. I checked both statements in the book. The original source is Fagin–Stockmeyer–Vardi (Inform. and Comput. 120, 1995), not Hanf 1965. Please cite FSV 1995 and Libkin Theorem 4.24.

**(c) Same convention in Theorem 2.3.** The step "F contains itself, hence PRDim(F) > k" assumes F has distinct rows. If it does not, append one pendant point per row plus one isolated point, with matching row complementations. The result is a complemented forest with distinct rows that contains F, and the contradiction follows as before. One sentence is enough.

### R3. Lemma 2.1(2): the orientation is reversed

The proof orients each forest "away from its roots" and concludes that every out-degree is at most a. Orienting away from the roots bounds the **in**-degree. It should say "toward its roots" (each vertex points to its parent). The rest of the proof is correct, including the new 32a constants.

### R4. Uncountable-hypothesis caveat: the citation is narrower than the claim

The caveat now appears everywhere I asked for it. However, BNSV Theorem 7.2 covers only **point functions**, at accuracy (1/3, 1/3). The document uses it for "POINT_ℕ, binom(ℕ,k), infinite forests" at every α < 1/2. The broader claim is true and has a short proof, which should be added:

> **Claim.** If 𝒞 is infinite and 𝓗 is countable, no pure-DP learner with outputs in 𝓗 learns 𝒞, for any α < 1/2, β < 1, ε > 0.
>
> *Proof.* Let μ be the law of the learner's output on a fixed dataset. Then μ(B_α(c,D)) ≥ δ := (1−β)e^{−εn} for all c and D. Since 𝓗 is countable, some finite 𝓗₀ ⊆ 𝓗 has μ(𝓗₀) > 1 − δ, so 𝓗₀ meets every ball. Suppose c(x) ≠ c(x′) but every h ∈ 𝓗₀ has h(x) = h(x′). Under D = ½δ_x + ½δ_{x′}, every h ∈ 𝓗₀ then has error ½ > α, a contradiction. Hence 𝓗₀ separates 𝒳_eff, so |𝒳_eff| ≤ 2^{|𝓗₀|} and |𝒞| < ∞. ∎

This also subsumes the "short proof for countable 𝒞" in Theorem 3.3(2).

### R5. `verify.py`: the replacement assertions are still vacuous

- **Haussler (line 1126).** The code asserts `log(N) >= log(N) - 3.386`. This holds for every N and tests nothing. The bound is now *positive*, which is an improvement, but "verified non-vacuously" is wrong, since ln Cov^prop(POINT_N) = ln N is assumed, not computed. Relabel it as an evaluation of the bound.
- **Parseval on classes (line 1029).** At α = 0.25 the right side is 4e^{k′} ≥ 16 on every listed class, while d* ≤ log₂|𝒳| ≤ 3. It cannot fail. The comment calls it "Non-vacuous".

*Suggested real test.* Use the m coordinate functions on {0,1}^m at small α. The authors' own solver gives these certified values at α = 0.05, improper and proper alike:

| m | d* | e^{k′}/(1−2α)² |
|---:|---:|---:|
| 2 | 2 | 2.469 |
| 3 | 3 | 3.704 |

The bound is then within a factor 1.24 of tight. The exhaustive check in Experiment 5 is genuine.

---

## 2. Independent audit of the Parseval strengthening

**Lemma 3.2a: correct.**
- The 2^m points x_y are distinct, and the identity f̂_h({i}) = 1 − 2 err_{D,c_i}(h) holds with the stated sign convention.
- Bessel gives at most (1−2α)^{−2} covered indices per h. The argument never uses h ∈ 𝒞, so it holds for every 𝓗.
- Averaging over μ gives m e^{−k′} ≤ (1−2α)^{−2}. Finiteness of d* follows, because m was arbitrary.
- *Small gap.* For infinite 𝒞 the infimum defining Cov may not be attained, yet the proof picks μ with μ(B) ≥ e^{−k′} exactly. Use e^{−k′−τ} and let τ → 0. The same sentence is needed in Lemma 3.1 and Theorem 3.2.

**Theorem 3.3(1), constant 1: correct.**
- Both prerequisites d, d* ≥ 1 hold for |𝒞| ≥ 3, and the |𝒞| = 2 case is handled.
- d ≤ k′/((1−H₂(α)) ln 2) enters only through a logarithm, so 1 − H₂(α) moves from the leading coefficient into the additive constant. This is why the constant becomes 1.
- The inversion (k′ ≥ L versus k′ < L) is valid. I checked both displayed inequalities on a grid: α ∈ {0.01, 0.1, 0.25, 0.4, 0.49} and 20,000 values of k′ in [ln 2, 200].
- The upper bound ln ln|𝒞_N| + O_α(1) is proved in Theorem 3.5, so constant 1 is optimal. The 2 ln ln ln|𝒞| term is not shown to be necessary, and the document does not claim it is.

**Theorem 3.4, factor 2 + o(1): correct.**
- The two contributions are ln m ≤ k′ + O(ln(1/η)) and ln T ≤ ln ln(|𝒞||𝒳_eff|) + O(ln(1/η)). The second is at most k′ + 2 ln(k′+5) + O_α(1).
- The O_α(1) term is absorbed into O_α(ln(1/η)) because η < 1/2.
- The randomized selector repairs G1. Choice functions are finite in number, Z_t ∈ [0,1] are independent, Hoeffding gives failure below 1/(|𝒞||𝒳_eff|), and averaging over D, t and h produces the required h.
- *Wording.* The factor 2 + o(1) compares DRDim with **ln Cov**. The text says it characterizes "proper pure-DP sample complexity", which is known only up to constants and a change in α. Please say "ln Cov^prop".

## 3. Independent audit of Theorem 2.4

Apart from R2, the proof is sound.

| Step | Finding |
|---|---|
| Order of quantifiers | q, B → r → p, d → t(q,d) → q_LPS → F, H. Not circular. |
| LPS parameters | p, q_LPS ≡ 1 (mod 4) with symbol −1 gives the bipartite graph on PGL(2,q) with q(q²−1) vertices. Infinitely many such q exist. ✓ |
| Girth | Girth > 2r + 1 makes every radius-r ball an induced tree. ✓ |
| Ball types | G contributes only the two root types (sorted by side), and each already occurs at least t times in F. ✓ |
| Radius | r = 3^q exceeds the required (3^q − 1)/2. ✓ |
| Expander bound | I get at most 7.7·N/d covered concepts at α = 1/8, so ln Cov_{1/8} ≥ ln(d/7.7). ✓ |
| Transfer to H | Improper PRDim is monotone under submatrices. ✓ |

---

## 4. Status of Round-1 items

| Item | Status | Note |
|---|---|---|
| Priority 1: AMSY, Feldman–Xiao, EHK/HWZ credit | **Fixed** | Checked against AMSY Theorem 2.6 and Question 6.2. They do leave quantitative dependence open. |
| Priority 2: BNSV caveat | **Fixed in placement**, overextended | R4 |
| Priority 3: G1 | **Fixed** | Section 2 |
| Priority 3: G2 | **Fixed** | Now posed as an open question. |
| Priority 4: Parseval | **Fixed** | Section 2 |
| B1 | **Fixed** | 1 + 1/ln 2 ≈ 2.443 < e. ✓ |
| B2 | **Fixed** | Expected error is ¼ + α/2 < ½ for all α < ½. ✓ |
| B3 | **Fixed** | The certified shift ln 5 → ln 6 reproduces. |
| B4 | **Partly** | The max over f₂ is fixed; the coverage claim is false (R1). |
| B5 | **Partly** | The finite comparison and LPS congruence are fixed; see R2. |
| B6 | **Fixed** | |
| B7 | **Fixed** | Error formula, hypergeometric tail and δ₀ margin rechecked. The limiting margin is (1−2α₂)/4. ✓ |
| B8 | **Fixed** | ⌈N/2⌉ confirmed by maximizing over all subgraph sizes for 2 ≤ N < 40. |
| Lemma 2.1(2) Markov constant | **Fixed** | But see R3. |
| Priority 6: certification labels | **Fixed** | See Section 5. |
| Priority 6: vacuous assertion | **Not fixed** | R5 |
| Priority 7: reframing | **Mostly** | See Section 6. |

## 5. `verify.py`

It exits with code 0 in about 57 s, and all assertions pass. Every number I compared in SOLUTION.md Section 5 matches the output.

- **EML bound: correct.** I rederived the threshold τ(s) and the projection-factor inequality. It needs no assumption on d/n.
- **Hard-coded dimensions: removed.** The 2-versus-1 tests in `exact_dims_k22_free` are valid for K_{2,2}-free matrices.
- **Labels: honest.** The four `LB` entries are shown with ≥ in the table.
- **Tolerance.** The 10⁻⁴ tolerance applies to the LP value v, not to ln Cov, where it is about 10⁻⁴/v (up to roughly 10⁻³). The separation MILP also works at α + 10⁻⁴. Please state this.
- **Cosmetic.** HiGHS debug lines still reach stdout after the final message.

## 6. Optional improvements

1. **Verdict line.** "Part 2 … is sharply resolved" is too strong. The floor, dichotomy and derandomization are sharp, but no combinatorial characterization of ln Cov^prop for a general finite class is given. "Substantially clarified" would be accurate.
2. **Separation map.** Two entries have no proof in the text. Both are true.
   - *k-sparse, proper Θ(k log(N/k)).* Theorem 3.2 alone does not give this. Use D = ½Unif(c) + ½Unif(c̄) and count the k-sets with large overlap (for N/k above a constant depending on α).
   - *𝒞_N, improper Ω(log log N).* For a typical 𝓗₁, any fixed set of c·log|𝓗₁| columns is shattered, so the VC dimension gives the bound.
3. **Theorem 2.3(2).** Set f₁(∞) := ∞, since Dim_𝒲 can be infinite on a finite class if the families 𝒲_m stabilize.

---

## 7. What I checked and did not check

**Checked directly:** all proofs in Sections 1–3 of SOLUTION.md; the full `verify.py` run; separate scripts for R1, R2, R5, the arboricity value and the inversion in Theorem 3.3; and the relevant passages of BNSV (Theorems 1.6 and 7.2), AMSY, Feldman–Xiao and Libkin Chapter 4.

**Not redone:** the Round-1 novelty search. I also did not recheck the EHK and HWZ statements against the papers in this round.

## Sources

- Bun, Nissim, Stemmer, Vadhan. arXiv [1504.07553](https://arxiv.org/abs/1504.07553)
- Alon, Moran, Schefler, Yehudayoff. arXiv [2304.03996](https://arxiv.org/abs/2304.03996)
- Feldman, Xiao. arXiv [1402.6278](https://arxiv.org/abs/1402.6278)
- Libkin. [*Elements of Finite Model Theory*](https://homepages.inf.ed.ac.uk/libkin/fmt/fmt.pdf), Theorems 4.12 and 4.24
- Lindell, Towsner, Weinstein. arXiv [2507.12450](https://arxiv.org/abs/2507.12450), Theorem 3.3, which attributes the threshold theorem to Fagin–Stockmeyer–Vardi
