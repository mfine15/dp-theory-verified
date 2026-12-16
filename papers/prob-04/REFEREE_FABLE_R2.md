# Round-2 referee report: Open Problem #4, `SOLUTION.md` (revised)

**Verdict: MINOR REVISION**

- Every theorem, lemma and corollary is now correct as stated. I found no gap in any proof, including the new Lemma 2 and the repaired Theorem 3.2.
- All seven required changes from Round 1 were made. Five are fully resolved. Two (scope of the barrier, literature) leave incorrect sentences behind.
- Four text corrections and one test fix are required (§2). None touches a proof. I do not need to see the paper again if they are made as described.

As before, nothing here resolves Open Problem #4, and the document does not claim to.

Files reviewed: `SOLUTION.md` (sha1 `2e909772…`) and `verify.py` (sha1 `b3f5e4a9…`). Neither was modified.

## 1. Status of the Round-1 items

| Round-1 item | Status | What I checked |
|---|---|---|
| Lemma 1 direction | **Resolved** | Δ > 2α ⇒ conflict ⇒ Δ > α. Both proofs are correct, and the 2-point example is right. |
| Corollary 1 uses γ = α | **Resolved** | The disjointness step is correct with strict `< r` and 2r-separation. |
| `G_{γ/2}` naming | **Resolved** | G_α and H_γ are now separate graphs. ω(G_α) ≤ ω(H_α) is correct. |
| γ → 1 edge case, v = 0 | **Resolved** | log(e/γ) is used throughout. |
| False χ(G_α)-cover claim deleted | **Resolved**; notation slip | No χ-based lower-bound claim remains. See R3. |
| Corollary 1 limited to unique decoding | **Mostly resolved** | Corollary and "Scope" items 1–2 are correct. One over-strong "must" remains in §5.2. See R1. |
| Late-2026 landscape | **Mostly resolved** | The three papers are cited for results they do contain. See R2. |
| Attribution to Moran–Yan | **Resolved** | Mechanism and subspace result are both credited. |
| Lemma 2 (growth function) | **Correct** | See §3. |
| Theorem 3 for rank ≤ d flats and k-unions | **Correct** | See §3. |
| ε ≤ 1 for the sample bounds | **Resolved** | |
| `verify.py` uses ε′ = ε/2 | **Resolved** | |
| `verify.py` tests the Theorem 1a recursion | **Not effective** | The test is almost vacuous. See R5. |

## 2. Required corrections

### R1. §5.2 replaces one false dichotomy with another
The text says stronger lower bounds "**must** therefore use **either** fractional/measure packings … **or** sample-level privacy tracing". Corollary 1 rules out one route. It does not show that only two others exist. Known counterexamples to the dichotomy:

- The Ω(log\* d_L) bound of Alon–Livni–Malliaris–Moran uses a Ramsey argument on thresholds. It is neither of the two.
- Alon–Moran–Schefler–Yehudayoff characterise **approximate** DP learnability by the **integral** clique number of the contradiction graph on size-m *datasets*. That is an integral, pairwise-conflict quantity which Corollary 1 does not bound usefully.

The same paper is misdescribed in two other places:

- §1 table, last row: "Fractional / cover characterizations for pure & approximate DP". In that paper, fractional clique number is for **pure** DP, and ordinary clique number is for **approximate** DP.
- "Scope" item 2, third bullet, credits the paper with saying that integral cliques govern "pairwise-conflict packings". It omits that they characterise approximate-DP learnability. It should also say that the paper's graph is on datasets, whereas G_α is on pairs (D, c).

**Fix:** replace "must … either … or" with "must go beyond integral output-level packings; known alternatives include …", and correct the two descriptions.

### R2. The open question is misquoted and the gap is understated
- **NST Open Question 2 does not ask for constant VC dimension.** I read the PMLR text. It asks for |C_κ| → ∞, log|C_κ| **superpolynomial in VC(C_κ)**, and sample complexity Ω(log|C_κ|). The document's version, VC = O(1), is a stronger special case. §1 item 2 and §5 item 2 should say so.
- **"Exponential gap" should be "doubly exponential gap".** If t = log log log|C|, then log|C| = 2^(2^t). This appears in §1 and §5.2 (and in `REVISION_NOTES.md`).

The second point matters because this gap is what the document now presents as the remaining frontier.

### R3. "χ(G_{1/3}) = 1" and "G_α has no edges" are false under the document's own definition
G_α(C) is defined on **all** pairs (D, c). On that graph the 3-point class does have conflicts: take D to be the point mass at point 1, with concepts 000 and 110. The line example fails in the same way.

Both examples are correct for the **subgraph induced on the listed tasks**. Say that, and state the conclusion for families of tasks. The document gives no example for the full graph G_α(C).

### R4. The Dharangutte–Sanyal lower bound is stated without its hypotheses
Their Theorem 7 requires **3 ≤ d ≤ D**, with ε ≤ 0.1, δ ≤ cε and α below a constant. The §1 table and Theorem 3.1 state Ω(d·min{log p, log(ε/δ)}/(αε)) for "dim ≤ d" with no restriction.

- At d = 1 the bound is **false** for improper learners. Hash each 1-dimensional subspace into a random set at rate Θ(α). This is a probabilistic representation whose size does not depend on p, so even pure DP needs no log p.
- "For large F_p, this matches" also needs a condition. Their Remark 1 gives tightness when p ≥ ε/δ, δ ≤ min{α, ε²} and β is constant.

**Fix:** add "d ≥ 3, small constant α and ε, δ ≤ cε" to the bound, and the Remark 1 condition to "matches".

### R5. The new peeling-recursion test checks almost nothing
`verify_theorem1a_peeling_recursion` draws concepts and clusters at random. The cluster diameter η is then nearly always larger than the overlap γ_t, so both thresholds are negative and the assertions hold trivially. Re-running its generator with the same seed:

| Invariant | Instances where the threshold is positive |
|---|---|
| I1 (γ_t − η > 0) | **13 of 1,500** |
| I2 (γ_t − 2η > 0) | **4 of 1,500** |

The "13,427 surviving pairs" quoted in §7 and in the revision notes is therefore misleading.

**The theorem itself is fine.** I used a generator whose cluster concepts nearly agree on the pivot's support and differ elsewhere, on shared mass. Over 20,000 instances it gave 4,862 non-vacuous I1 cases and 3,243 non-vacuous I2 cases. There were no violations: worst slack −5.6e−17 for I1 (rounding) and 0 for I2.

**Fix:** use a generator of that kind, and report only the non-vacuous counts.

## 3. Proof audit of new and changed material

**Lemma 2: correct.**
- The Chebyshev step gives 16/(pn) < 1/2 for n ≥ 32/α.
- 5(Y−X) − (X+Y) = 2(2Y−3X) > 0 holds in the stated event.
- Swapping preserves m_h and L. Hoeffding gives exp(−(m_h/5)²/(2L)) ≤ exp(−m_h/50) ≤ exp(−3αn/200).
- The case L = 0 contributes probability 0.

**Theorem 2: correct.**
- Both branches of Λ check, as does ln(e^ε+1) ≤ ε + ln 2.
- Over 20,000 random parameter settings, with ε from 1e−4 to 100 and Δ = 0 included, the private term needed an absolute constant of about 7.4. The bound is uniform, as claimed.

**Theorem 3.1: correct.**
- Capping the rank keeps parents in the candidate set, because rank(W) = rank(F) − 1.
- The exchange step uses only closures of finite sets, so infinite rank causes no problem.
- VC ≤ d and Ldim ≤ d are both proved correctly. The affine case is correctly given rank ≤ d+1.

**Theorem 3.2: correct, and the Round-1 gap is closed.**
- Π(2n) ≤ (2en/d)^{kd} is valid for 2n ≥ d.
- The substitution u = 3αx/400 gives n_UC = O((kd·log(2k/α) + log(2/β))/α), with no log k · log(1/α) product. The sufficient condition had no failures over 60,000 numerical checks, including at 3× and 50× the threshold.
- (1+t)^k − 1 ≤ 2kt holds because kt < 1/4. The multinomial count and the choice A = k, R = kd are consistent with Λ.

**Theorems 1a, 1b and Corollary 1:** re-checked line by line, with no issues.

**Independent privacy audit.** I wrote a separate implementation from a rank oracle and used the theorem's full Λ. It covered five systems:
- vectors in F₃³,
- the affine plane AG(2,3), with k = 1 and k = 2,
- the Vámos matroid, which is not representable over any field,
- the free matroid with k = 2.

Each was run at (ε, δ) = (1, .05), (.2, .5), (4, .9). The largest divergence was 0.37·δ. For the k = 1 systems, 240 disappearing candidates satisfied the rank, error-stability and multiplicity axioms exactly.

## 4. Literature check

I read the relevant statements in each paper. I did not check the proofs in the 2026 preprints.

| Citation | Result |
|---|---|
| Stemmer–Tsfadia `2611.39890` (v2, 13 Dec) | **Accurate.** Thm 1.1: VC ≤ 2, Ldim ≤ L, n = Ω(L log L) at δ = 1/(2n^1.1). Thm 1.2: Ω(log log log\|H\|). Their proof gives only Ω(L) at δ = 1/(2n), so keep the δ qualifier next to "settled". |
| Moran–Yan `2610.23160` | **Accurate** for Theorems 1–3. |
| Dharangutte–Sanyal `2610.41980` | **Form accurate, hypotheses missing** (R4). |
| Alon–Moran–Schefler–Yehudayoff `2304.03996` | **Misdescribed** (R1). |
| NST, COLT 2026 | **Open Question 2 misquoted** (R2). |

A brief search found no later paper that changes the stated frontier. It was not an exhaustive novelty search.

## 5. Optional improvements

1. **Corollary 1 also applies to the true Open Question 2.** The exponent (v/α)·log(e/α) is polynomial in v, so the barrier covers growing VC dimension too. This would strengthen §5.2.
2. "Direct substitution-DP constants" is listed as new. Moran–Yan's footnote 1 already handles replacement adjacency for ε ≤ 1. Only ε > 1 is new.
3. Cite Karni–Tsfadia (`2610.05102`) beside Theorem 3.2. They give a general composition theorem for proper private learners that includes unions.
4. Define n_UC as a threshold beyond which the inequality holds for **all** larger n. Theorem 2 uses it that way. The stated bounds already satisfy this.
5. "(d−1)-point functions" is left over from the uniform-matroid version. With the rank cap, the free matroid gives sets of size ≤ d.
6. State that the empty set counts as an affine subspace. Otherwise the affine learner is not always proper.
7. Lemma 1 says both implications are sharp but shows only the second. For the first, take two points of mass α under both distributions, with c₁ and c₂ differing on both points. Then Δ = 2α with no conflict.
8. Unescaped `|` characters in three table rows (lines 20, 22 and 40) split the cells in standard Markdown. Use `\lvert … \rvert`.

## 6. `verify.py`

It exits 0 and all checks pass, in about 14 s including environment setup. The printed values match §7, and the counts of 700 audited pairs and 579 non-realizable pairs add up. The privacy audit, the Lemma 1 checks, the 3-point example and the k = 2 utility test are meaningful. The peeling-recursion test is not (R5).

## 7. Conclusion

The contribution is sound: Theorems 1a and 1b, a correctly scoped Corollary 1, and an honest extension of Moran–Yan. Make corrections R1–R5 and the note is acceptable.
