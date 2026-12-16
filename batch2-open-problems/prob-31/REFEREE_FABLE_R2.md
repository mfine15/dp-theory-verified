# Round-2 referee report: Problem #31, "Exact Constant-Factor Optimality in Continual Counting"

**Reviewed (2026-12-16, none of these files modified):**

| File | sha256 |
|---|---|
| `SOLUTION.md` | `a7b698c9…7585` |
| `verify.py` | `ad0b21ff…7af7` |
| `REVISION_NOTES.md` | `b58b6e6c…8f0e` |
| `REFEREE_FABLE.md` | `ac372d5e…f0ed` |

## 1. Verdict: **MINOR REVISION**

**The leading-constant results are correct.** I re-derived Lemmas 1–4, Theorems 1–4, Theorem 2B, Corollary 1 and Propositions 3, 5.2 and 6, and could not break them. Both Round-1 P0 findings are fixed. In particular, the law ln(μT)/(πμ) on {0,1}^T is proved for RMSE and MaxRMSE.

**The paper is not acceptable as it stands**, because the revision introduced or kept some false statements:

1. **Proposition 2(3), the "exact" second-order separation, is false on part of its stated regime.** It contradicts the paper's own Proposition 2(2). (R2-P0-1)
2. **Proposition 2(1) is false for large μ.** (R2-P1-1)
3. **The average-RMSE gap listed as open is not open.** Lemma 4 closes it in a few lines, and the proof is in Section 4. (R2-P1-2)
4. **Two cited results are misstated in a way that makes them false.** (R2-P1-3, R2-P1-4)

I recommend a minor revision despite the P0 because every repair is local, is given below, and leaves Theorems 1–4 and Corollary 1 untouched. **Acceptance is conditional on R2-P0-1 and R2-P1-1 to R2-P1-4.**

## 2. Round-1 findings, point by point

| R1 item | Status | Comment |
|---|---|---|
| P0-1 Corollary 1 on {0,1}^T | **Fixed** | Parts 1–4 and the "if and only if" boundary all check |
| P0-2 Theorem 2 display | **Fixed** | Three regimes are exhaustive for T ≥ 3; no hidden O(·) term |
| P1-1 second-order separation | **Fixed in the main regime, overstated at the edge** | R2-P0-1, R2-P1-1 |
| P1-2 sharpness claim | **Mostly fixed** | Still says Theorem 3 is sharp "on {0,1}^T" (R2-P2-1) |
| P1-3 Proposition 3 | **Fixed** | Distribution-free proof is correct and uniform in T |
| P1-4 Proposition 5.2 | **Fixed** | Jensen on affine pieces, contact set and equality case all check |
| P1-5 uniqueness of P^(1/2) | **Fixed** | Link to mechanisms is now labelled heuristic |
| P1-6 Nishiyama, Timpanaro et al. | **Fixed** | Eq. (30), Theorem 1 and the csch² formula match the sources |
| P1-7 normalized square root | **Partly fixed** | Cited, but the source's o(1) was dropped (R2-P1-3) |
| P1-8 Laplace crossover | **Fixed, but superseded** | A paper already cited gives about 1.05 ln T (R2-P2-2) |
| P1-9 2026 literature | **Fixed** | One omission on Cai–Li (R2-P2-3) |
| P1-10 the 1.25% claim | **Fixed** | 1.01265, 1.09164 and 1.01698 reproduced |
| P2-1 to P2-6, P2-8 | **Fixed** | The unproved lattice remark is gone |
| P2-7 ℓ_∞ range | **Not fixed correctly** | Range added, but the bound is still false for very small δ (R2-P1-4) |
| P2-9 tone | **Fixed** | One stray "identically!" in the Lemma 4 proof |
| `verify.py` audit | **Mostly fixed** | Remaining problems in Section 6 |

## 3. Findings

### P0: must fix

**R2-P0-1. Proposition 2(3) is false when ln(μT) = o(ln T).**

It claims that whenever μ → 0, μ⁴ln T = O(1) and μT/√(ln T) → ∞,

inf MaxRMSE = (1/μ)·((1/π)ln T − (1/2π)ln ln T − (1/π)ln(1/μ) + O(1)).

The correct second-order term is ln ln(**μT**), not ln ln T.

*Counterexample.* Take μT = (ln T)². All stated hypotheses hold. The claimed main term is (1/π)ln(μT) − (1/2π)ln ln T. The paper's own Proposition 2(2) gives the lower bound (1/π)ln(μT) − (1/2π)ln ln(μT) − O(1). That exceeds the claim by (1/2π)(ln ln T − ln ln(μT)), which is unbounded. In units of 1/μ:

| ln T | Claimed value (without O(1)) | Theorem 2B(1) lower bound | Block upper bound | Lower bound − claim |
|---|---|---|---|---|
| 10² | 2.199 | 2.560 | 3.746 | 0.361 |
| 10⁸ | 8.795 | 11.120 | 12.377 | 2.325 |
| 10⁶⁴ | 70.362 | 92.870 | 94.149 | 22.508 |
| 10²⁵⁶ | 281.447 | 374.096 | 375.376 | 92.648 |

*Where the proof breaks.* The proof first uses ln(1/μ) ≤ (1−c)ln T, which would be enough, but this is not in the statement. It then says that b ≍ √(ln T)/μ works "directly whenever μT/√(ln T) → ∞". That is true for the lower bound only. For the upper bound, the squared bias is of order ln T/μ². After the square root it costs about ln T/ln(μT), in units of 1/μ, and that is unbounded here.

*Fix, either one:*
- **Better:** state it with ln ln(μT). For μ → 0, μT → ∞ and μ⁴ln T = O(1), the savings are **(1/μ)((1/π)ln(1/μ) + (1/2π)ln ln(μT) + O(1))**. Parts 1 and 2 already prove this, and the table shows a constant gap of about 1.28 between the bounds.
- **Or:** keep ln ln T and add the hypothesis ln(μT) ≥ c·ln T for a fixed c > 0.

The same error is in the "Unbiased vs. Biased" table row, which also omits any condition on μT, and in verdict item 2. My Round-1 Section 4.1 stated the savings without this condition too, so this slip is partly mine. The zCDP version needs the same change.

### P1: serious

**R2-P1-1. Proposition 2(1) is false for large μ.**
It asserts, for all μT ≥ e, an O(1) that is "an absolute constant independent of μ and T". If μ > √(ln(μT)), the choice of b is clipped to 1. Then M_block outputs ½ at t = 1, so its error is exactly ½. The claimed bound tends to 0 as μ → ∞ with T fixed.

| T | μ | O(1) needed for the claim to hold |
|---|---|---|
| 10 | 20 | ≥ 8.6 |
| 10 | 100 | ≥ 48.1 |
| 1000 | 1000 | ≥ 496.0 |

*Fix.* Add the hypothesis μ ≤ √(ln(μT)); μ ≤ 1 suffices. Corollary 1 uses only μ → 0 and is unaffected.

**R2-P1-2. The average-RMSE second-order "open problem" follows from Lemma 4.**
The table, verdict item 2, the Proposition 2 remark and Open Question 2 all say that a factor-of-2 gap remains open for average RMSE. Section 4 closes it: the padding in Theorem 2B(2) is unnecessary, and **average RMSE has the same exact second-order term as MaxRMSE.**

The present text also understates its own results. It says the RMSE lower bound allows savings up to (1/πμ)ln ln T + (2/πμ)ln(1/μ). Theorem 2B(2) already gives coefficient 1/π, not 2/π, on ln(1/μ).

**R2-P1-3. Proposition 1(4) drops the o(1), which makes it false.**
Theorem 1 of arXiv:2509.14334 reads γ_F ≤ 0.748 + ln n/π **+ o(1)** and γ_2 ≤ 0.846 + ln n/π **+ o(1)**. `SOLUTION.md` states both for every T. At T = 2, Proposition 1(2) itself gives γ_F, γ_2 ≥ 1.1180, while the claimed upper bounds are 0.9686 and 1.0666. The nuclear-norm bound contradicts the γ_F claim for T ≤ 15 and the γ_2 claim for T ≤ 3.

The bounds displayed for RMSE(M_NSR) and MaxRMSE(M_NSR) also fail at every size I computed, because convergence is slow:

| T | 2 | 16 | 256 | 1024 | 4096 | claimed |
|---|---|---|---|---|---|---|
| ‖L‖_F‖R‖/√T − ln T/π | 0.9265 | 0.8265 | 0.7922 | 0.7850 | 0.7800 | ≤ 0.748 |
| ‖L‖_{2→∞}‖R‖ − ln T/π | 0.9549 | 0.9007 | 0.8799 | 0.8744 | 0.8704 | ≤ 0.846 |

*Fix.* Restore "+ o(1)" in Proposition 1(4), the M_NSR display, the two fixed-parameter table rows, the proof of Corollary 1 and the proof of Proposition 2. No asymptotic conclusion changes.

**R2-P1-4. The ℓ_∞ lower bound quoted in Section 8.3 is false for very small δ.**
The text attributes Ω((1/ε)√(ln(1/δ))·(ln T)^(3/2)), for "sufficiently small δ", to both 2026 papers.
- If ln(1/δ) ≫ ln T, this exceeds the O((ln T)²/ε) error of the pure-DP Laplace tree, which is a valid mechanism. It also contradicts the paper's own Section 7.
- Harrison–Leeman's Theorem 1 has the factor √(1 + min{L, log(η/δ)}), with η = max{ε, δ} and L = log(Tη).
- Bairaktari–Dahl–Larsen's Theorem 1 is Ω(log^(3/2) T / max{ε, δ}), with **no** √(ln(1/δ)) factor.

*Fix.* Replace ln(1/δ) by min{ln(ε/δ), ln T} for 0 < δ ≤ ε/2, credit that form to Harrison–Leeman only, and quote the other bound as stated. The μ-GDP consequence survives.

### P2: minor

1. **R2-P2-1. Theorem 3 is not "sharp on {0,1}^T".** Theorem 3 concerns ℤ^T, and its bound does not hold for biased mechanisms on {0,1}^T. Theorem 4 parts 1–2 show sharpness of **Theorem 1** only. Correct the table row, verdict item 3 and the "Significance" bullet. Optional addition: the text says no matching ℤ^T construction is known for μ-GDP, but rounding x + N(0, μ⁻²) to the nearest integer comes close. It is unbiased on ℤ^T, and its variance times C\*_GDP tends to 8/π ≈ 2.546 (numerically 2.591, 2.579 and 2.551 at μ = 6, 8, 24). It therefore beats the continuous Gaussian exponentially for H_T.
2. **R2-P2-2. The 1.831 ln T crossover is not the best available.** Arkhipov–Kalinin (2607.08963, Theorem 1.1), already cited, has pure-DP MeanSE constant 0.0710·(log₂T)³/ε², that is 0.2132·(ln T)³/ε². This moves the crossover to ln(1/δ) ≈ **1.052 ln T**. Also, the binary-tree constant is 14.818, not 14.819 (it appears in the table and Proposition 4).
3. **R2-P2-3. Cai–Li also covers GDP.** Section 6.1 of 2609.16895 transfers its efficiency theory to μ-GDP. The entry mentions only zCDP, although the paper claims novelty under μ-GDP.
4. **R2-P2-4. Theorem 3's box threshold is weaker than necessary.** Lemma 4 removes the ln ln T savings for P_T once N ≥ 2π√(ln T/C), instead of N ≥ 4 ln T/C.
5. **R2-P2-5. Small proof slips.** In Proposition 2(2), the ceiling in b adds an O(1/b) term to ln m. In Proposition 3, "MSE(M) =" should be "≥", since Z₁ need not have mean zero. Neither affects the result.

## 4. Proof that closes the average-RMSE gap (R2-P1-2)

**Claim.** For every 2 ≤ b ≤ T/2, with m = ⌊T/b⌋ and σ̄_m = ‖P_m‖_\*/m, every mechanism on {0,1}^T satisfies

**sup_x RMSE(M; x) ≥ √(mb/T) · (σ̄_m − ½)/√(C + I_b).**

*Proof.*
1. Use the unpadded embedding of Theorem 2B(1), with S ~ π_b^{⊗m}. At time t = (r−1)b + q, with 1 ≤ q ≤ b, the true prefix sum is Σ_{a<r} S_a + min(S_r, q).
2. Raising S_r from s to s+1 raises min(S_r, q) by 1 exactly when s < q. So the w-averaged derivative matrix of the target at offset q is A^(q) = P_m − (1 − c_q)I, where c_q = Σ_{s<q} w(s).
3. The proof of Lemma 4(2) uses only the averaged derivative of the target, so it applies with A replaced by A^(q). The spectral step of Lemma 4(3) holds for any square matrix. Hence the average MSE over the m times with offset q is at least (‖A^(q)‖_\*/m)²/(C + I_b).
4. By the triangle inequality, ‖A^(q)‖_\*/m ≥ σ̄_m − (1 − c_q).
5. By symmetry of w, the average of 1 − c_q over q is (1/b)Σ_s s·w(s) = (b−1)/(2b) < ½. The function x ↦ (max(x, 0))² is convex and non-decreasing, and σ̄_m > 2/π > ½. Averaging over q and applying Jensen gives (σ̄_m − ½)²/(C + I_b). The mb times used are a fraction mb/T of all times. ∎

**Consequence.** Take b = ⌈2π√(ln L/C)⌉ with L = √C·T. Since mb/T ≥ 1 − b/T, the prefactor costs only O(1), and

RMSE(M) ≥ (1/√C)·((1/π)ln L − (1/2π)ln ln L − O(1)).

This matches M_block. So in the corrected regime of R2-P0-1, the RMSE savings over unbiased mechanisms are also exactly (1/μ)((1/π)ln(1/μ) + (1/2π)ln ln(μT) + O(1)).

*Numerical check.* Offsets from (1/π)ln T in units of 1/μ, at μ = 0.1. The first column uses the paper's 0.846 without its o(1):

| T | Block upper bound | New RMSE bound | Theorem 2B(2) | Theorem 2 | Upper − new |
|---|---|---|---|---|---|
| 10⁶ | 0.060 | −1.623 | −2.027 | −2.196 | 1.683 |
| 10¹⁰⁰ | −0.359 | −2.136 | −3.516 | −3.166 | 1.777 |
| 10¹⁰⁰⁰⁰ | −1.093 | −2.889 | −5.745 | −4.654 | 1.796 |

The new gap stays bounded while the other two grow. In the brute-force runs of Section 5, the new bound never exceeded the actual error.

The authors should write this out as part of Theorem 2B, delete Open Question 2, and drop the padded version. The padded version remains correct but is weaker in the second-order term.

## 5. Attacks on the new mathematics that failed

- **Lemma 4(1).** I computed I_N exactly for every N from 2 to 3000. The sharper form in the proof, I_N ≤ 16 sin²(π/2N)(1 − 3/(2N)), was never violated and is an equality at N = 2 (I₂ = 2, against the stated bound 8). The boundary terms, Σcos²(πs/N) = N/2 − 1 and strict positivity of π_N all hold from N = 2.
- **Lemma 4(2)–(3).** Bessel, the product-prior orthogonality and the exact averaging of pair covariances are right. With γ_F computed exactly by SDP, the largest lower bound/actual ratio over 160 random mechanisms was 0.9997 (N = 2), 0.9756 (N = 4) and 0.9884 (N = 6).
- **Theorem 2B.** I ran 13,500 random mechanisms over nine (N, m, p) settings, mostly with prior-optimal decoders. Largest ratios were 0.856 for Lemma 4(3) at block ends, 0.210 for part 1 and 0.183 for part 2. The embeddings flip one bit per unit change, and mp/T > (1 − b/T)·p/(N+p) is correct.
- **Corollary 1(2).** With p = N⌈ln L⌉, b/T → 0 holds even when μT → ∞ arbitrarily slowly. Both directions close.
- **Theorem 2.** I compared the bound, optimised over K, with Bayes-optimal randomized response for nine values of T from 3 to 5000 and ρ from 10⁻³ to about 180. Largest ratios were 0.794 (intermediate), 0.849 (large C) and 0.917 (very small C). Undebiased RR at T = 3, ρ = 40 gives 2.915e−9 against a bound of 2.476e−9.
- **Second-order constants.** √C\*_GDP/μ = 1 + μ⁴/48 + … and √(C\*_zCDP/2ρ) = 1 + ρ/6 + … are right, so μ⁴ln T = O(1) and ρ ln T = O(1) are the correct conditions on that side.
- **Lemma 3 (norm proof), Lemma 2.1 (RR concavity) and monotonicity of sinh(2x)/x.** All correct.
- **Theorem 4.** Parts 1–3 are correct apart from the wording in R2-P2-1.
- **Proposition 3.** Correct for every i.i.d. law, including T-dependent laws. The choice η = (ln T)^(−1/2) works.
- **Proposition 5.2.** Correct, including uniqueness. The slopes are positive, so 1/V̂′ is well defined.

## 6. Audit of `verify.py`

It runs in about 1.5 s, exits 0, and is much better than in Round 1. Remaining problems:

1. **It misses R2-P0-1 and R2-P1-1.** Test 4d fixes μ = 0.1, so ln(μT) ≈ ln T throughout, and no test uses large μ. Add a sweep with μT = (ln T)² and a large-μ case.
2. **Test 7 reports something false.** It prints "k=19 Laplace beats Gaussian LB!" at T = 2²⁰, δ = T^(−1.90), using the asymptotic formula with a fractional tree height (RMSE 62.89). The real tree has height 5. Enumerating balanced base-19 digits for all t ≤ 2²⁰ gives RMSE **67.75**, which is *worse* than the Gaussian bound 63.74. Relabel the test as asymptotic, or use a much larger T.
3. **It uses 0.748 and 0.846 as finite-T upper bounds** in Tests 4c, 4d and 7 (R2-P1-3).
4. **The docstring overstates coverage.** It says Proposition 3 is verified on "discrete/Laplace" noise, but only continuous Laplace noise is tested. It also says 14.819 where the code prints 14.818.

## 7. Literature check

I checked all 26 cited arXiv identifiers through the arXiv API: every title and author list matches. For the key papers I also read the relevant statements in the PDFs, but not every proof.

| Paper | Description in `SOLUTION.md` |
|---|---|
| 2210.09571, 1904.07574 | Accurate |
| 2509.14334 | Constants right, o(1) missing (R2-P1-3) |
| 2408.07021 | Accurate, including δ = O(T^(−0.92)) |
| 2609.17650 v3 | Table 1 and blocking accurate; Section 8.3 misquotes the ℓ_∞ bound (R2-P1-4) |
| 2607.00876 | Version history now correct; Section 8.3 misquotes Theorem 1 (R2-P1-4) |
| 2609.16895 | Accurate for zCDP; GDP extension omitted (R2-P2-3) |
| 2607.08963 | Accurate, but its better constant is not used (R2-P2-2) |
| 2103.08721, 2406.02140, 2607.28703, 2608.08238 | Accurate |

I did not repeat the Round-1 novelty search. Nothing I read here already proves the 1/π constant for general mechanisms.

## 8. Required changes

| Item | Action | Needed for acceptance |
|---|---|---|
| **R2-P0-1** | Use ln ln(μT) in Proposition 2(3), the table and verdict item 2, or require ln(μT) ≥ c·ln T | Yes |
| **R2-P1-1** | Add μ ≤ √(ln(μT)) to Proposition 2(1) | Yes |
| **R2-P1-2** | Add the Section 4 bound and remove the "open" claims for average RMSE | Yes |
| **R2-P1-3** | Restore + o(1) on 0.748 and 0.846 | Yes |
| **R2-P1-4** | Correct the ℓ_∞ bound and its attribution in Section 8.3 | Yes |
| **R2-P2-1 to P2-5** | Wording, crossover constant, Cai–Li on GDP, box threshold, proof slips | Recommended |
| **`verify.py`** | Fix Test 7 and the docstring; add the two missing regimes | Recommended |

A third full review is not needed. A check that these edits were made as described would be enough.
