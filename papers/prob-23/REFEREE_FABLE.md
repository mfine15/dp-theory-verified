# Referee Report: Open Problem #23 (Adaptive / Concurrent f-DP Filters and Odometers)

**Reviewed:** `SOLUTION.md`, `verify.py` (both as of 2026-12-15)

## Verdict: MAJOR REVISION

The core supermartingale argument (Theorem 2) is correct, and so are the Theorem 1 counterexamples. However:

1. **Three headline claims are false as stated:**
   - the refunding clause of Theorem 3, read as a DP guarantee over all neighboring pairs;
   - the proof of Theorem 4b;
   - the "LIL-optimal" rate in Theorem 5b.
2. **The main results are not new.** Theorems 1a (qualitatively), 1c and 2 appear in Regehr et al. (arXiv 2602.15815), with large overlap in Tran et al. (arXiv 2602.06756). The spawning part of Theorem 3 follows from Haney et al. (CCS 2023). None of the three is cited.

`PROVED (Full)`, "completely resolve" and "first concurrent odometer" should be withdrawn. All three errors have repairs, given below. After repair, I doubt that the remaining new content meets a STOC/FOCS/Annals bar.

## Soundness table

| Item | Status | Comment |
|---|---|---|
| §1 preliminaries | Minor gap | Meet formula is wrong for infinite families (closure at α = 0 is missing) |
| Thm 1a (3-step pure DP, KOV, TV) | **Holds** | Reproduced with independent code |
| Thm 1b (log blowup) | **Bound holds; "violates" is false for 1/32 < δ\* ≤ 1/4** | Also disappears after adding ln 2 to ε\* |
| Thm 1c (2-step iff) | **Holds** | After the closure fix; fixed ordered pair |
| Thm 2 (residual filter) | **Holds** | Only a notational convention is missing |
| Cor 2.1 | (1), (3) hold; (2) needs hypotheses | "Laplace" example is wrong for the Laplace mechanism |
| Thm 3, SPAWN + QUERY | **Holds** | |
| Thm 3, CLOSE & REFUND | **True for one fixed pair; false as a DP filter** | Explicit counterexample below |
| Thm 4a (individual filter) | Holds after adding hypotheses | Meaning of f^(j), halting, and what is released |
| Thm 4b (non-separable halting) | **Proof false; statement repairable** | LS_max({0,…,0}) is 100, not 0 |
| Thm 5a (LIL impossibility) | **Holds**; the Ω claim is overstated | The lower bound is only "infinitely often" |
| Thm 5b (stitched odometer) | **Validity holds without refunds; the rate claim is false** | Overhead is linear in V |

## Major issues

### M1. Theorem 3: the refund rule is not a valid DP filter rule

**The missing quantifier.** The Bellman functional Φ^M_h, and hence f̃^M_h, is defined for a *fixed* pair (D, D′). The filter keeps a *single public* residual R_t, and the theorem claims F-DP for *every* neighboring pair. The refund condition R_t ≥ f̃_h ⊗ R_{t−1} never says which pair f̃_h refers to.

**Counterexample (worst-case remaining curve).** Let D = (x₁, x₂) be two bits, with neighbors differing in one record. M answers its first query with RR_ε(x₁) and its second with RR_ε(x₂). By parallel composition, M is RR(ε)-DP. Take F = RR(ε) and repeat:

1. SPAWN M with R = Id. This is valid, since RR(ε) ⊗ Id ≥ RR(ε).
2. Ask query 1.
3. CLOSE. The remaining interaction has worst-case curve RR(ε), so set R = RR(ε) ⊗ Id = F.

The budget is fully restored each time, yet the pair differing in x₁ suffers RR(ε)^{⊗n}. For ε = 0.5 the budget allows TV = 0.2449, but the actual TV is:

| n | 1 | 5 | 20 | 50 |
|---|---|---|---|---|
| TV | 0.2449 | 0.4412 | 0.7280 | 0.9199 |

**The other readings do not rescue the claim.**
- *Condition imposed for all pairs:* this is sound, but R_t must then dominate f̃_h ⊗ R_{t−1} for the *most* private pair. If M's remaining interaction ignores the differing record for even one pair, then f̃_h = Id and no refund is possible. This is the typical case.
- *f̃ computed from the true dataset:* R_t then depends on the data, which is the leak that Theorem 4b warns about.

**What is correct.** For a fixed pair, the proof is valid. In particular, choosing when to close M_j adaptively from *other* mechanisms' outputs causes no problem: the decision is F_{t−1}-measurable, p_t and q_t do not change, and S_t ≤ S_{t−1} holds pathwise. The problem is the quantifier over pairs, not the adaptivity.

**Repair.** Replace Φ^{M_j}_h with a public certified curve r_j(h) ∈ 𝒯 satisfying, for *every* neighboring pair:
- r_j(∅) ≥ f_new;
- ∫ Φ_{r_j(h,x,a)}(p dP/dM, q dQ/dM) dM ≤ Φ_{r_j(h)}(p, q) for every query x.

Refund against r_j(h). The existing proof then goes through verbatim and uniformly over pairs. This covers the useful case, where M_j runs its own internal residual filter and returns its unspent residual.

### M2. Theorem 5b: the odometer is not LIL-optimal

On (v_{k−1}, v_k] the threshold is constant and equals at least ε_{G_√v_k}(δ) = v_k/2 + c_δ√v_k + O(1). Just above v_{k−1}, its overhead over ε_{G_√v}(δ) is therefore at least **(η−1)v/2 − O(√v)**. This is linear in v for any fixed η > 1, not O(√(v log log v)). The displayed bound already shows this through its leading term ηv/2.

Computed just above a ladder point, with δ = 0.05 and π_k = 6/(π²k²):

| η | v | overhead / √(v ln ln v) | overhead / v |
|---|---|---|---|
| 2 | 1.0e3 | 13.9 | 0.604 |
| 2 | 1.0e6 | 318 | 0.504 |
| 2 | 1.1e12 | 2.9e5 | 0.500 |
| 1.1 | 1.0e6 | 32.9 | 0.053 |
| 1.1 | 1.0e12 | 2.8e4 | 0.050 |

**Repair (Gaussian case).** The proof discards the unspent residual. Keep it: with u = v_k − V_T, Theorem 2 gives S_T = q_T · δ_{G_√u}(λ_k/Λ_T). Numerically, δ_{G_√u}(e^{u/2−1}) ≥ 0.499 for u in [1e-4, 1e4]; this needs a short proof. Hence

Q(Λ_T ≥ λ_k e^{1−u/2}, k(V_T) = k) ≤ δ_{G_√v_k}(λ_k) / 0.499.

This permits the threshold log λ(v) = log λ_k − (v_k − v)/2 + 1, with λ_k calibrated at 0.499·π_kδ. Its leading term is v/2, and its overhead divided by √(v ln ln v) stays near 2.4–3.0 in my computation for v from 32 to 1.1e12.

**Other gaps in 5b:**
- Refunds need f̃ ⊗ F_a ≤ F_{a+Δ}. The assumption F_{v₁} ⊗ F_{v₂} ≥ F_{v₁+v₂} points the wrong way, so exact semigroup equality is needed. M1 applies as well.
- For T = ∞ with V_∞^max = ∞, k(V) is undefined and the partition over k misses that event. There, Q can be singular to P. Assume V_T^max < ∞ almost surely.
- The displayed rate fails for v ≪ v₀, because the threshold never drops below its k = 1 value. State it for v ≥ v₀.
- λ_odom can be +∞ when F_v has an atom at infinite loss. State the convention.

### M3. Theorem 4b: the counterexample is wrong

The proof takes q = max, D = {0,…,0}, D′ = {0,…,0,100}, and claims LS_q(D) = 0. For any neighbors, LS_q(D) ≥ |q(D) − q(D′)| by definition, so LS_q(D) ≥ 100. Both datasets halt and nothing leaks. The claim holds only under a removal-only sensitivity, which the text does not state.

**Repair.** Use the median of 5 points in [0, 100] under replacement, with D = (0,0,0,0,100) and D′ = (0,0,0,100,100). Then LS(D) = 0 and LS(D′) = 100 (checked by enumeration), so halting separates them with TV = 1.

The theorem should also say "can collapse". It is an existence result, not a statement about every data-dependent halting rule.

### M4. Priority

See the novelty section. The "Before vs. After" table describes as open several results that were published between 2022 and April 2026.

## Minor issues

1. **Theorem 1b, range of δ\*.** The bound K/5 · δ\* is correct, but it exceeds δ\* only for K ≥ 6. Exact values of adaptive δ/δ\* for the construction are below. For K = 2, 3, 4 even the best adversary choosing among the g_k does not violate the budget. Restrict item 2 to δ\* ≤ 1/32.

   | K | 2 | 3 | 4 | 5 | 6 | 8 | 12 | 20 |
   |---|---|---|---|---|---|---|---|---|
   | ratio | 0.422 | 0.658 | 0.900 | 1.146 | 1.394 | 1.893 | 2.892 | 4.892 |

2. **Theorem 1b, strength.** At outcome +k the total likelihood ratio is at most 2^{k+1} · 2^{K+2−k} = 2λ\*. The adaptive mechanism is therefore *pure* (ε\* + ln 2)-DP, and the blowup vanishes after an additive ln 2 in ε. Also, ε\* grows with log(1/δ\*). The fixed-ε\* version is numerical evidence only. State both facts.
3. **Meet formula (§1).** For g_n(α) = (1 − nα)₊, the convex hull of the infimum is 1 at α = 0 and 0 elsewhere. It is discontinuous, so it is not in 𝒯. Use the lower-semicontinuous closure. The dual identity, which is all the proofs use, is unaffected.
4. **Theorem 2, densities.** If p_{t−1} = 0, then P_t need not be absolutely continuous with respect to M̃_t. State the convention that p_{t−1}·dP_t/dM̃_t means d(p_{t−1}P_t)/dM̃_t.
5. **Theorem 2, meaning of "exact".** The theorem proves soundness. It does not show how to choose R_t. By Theorem 1c, {R : f_t ⊗ R ≥ R_{t−1}} is not closed under meets, so there is generally no best choice, and a poor choice wastes budget. A converse would justify the word: any sound rule that depends only on (f₁,…,f_t) is a residual filter, taking R_t to be the meet over all allowed continuations.
6. **Corollary 2.1(2).** The semigroup needs subtraction (θ_max − θ ∈ Θ). A non-degenerate infinitely divisible law has unbounded support, so the bounded PLD of the Laplace mechanism, or of any pure-DP mechanism, cannot generate such a semigroup. The Skellam example needs a precise definition.
7. **Theorem 4a, hypotheses.** Add the following:
   - f^(j)(x_j; τ) must bound T(M_new(D_S), M_new(D_{S∖j})) for *every* S containing j.
   - Neither S_new, |S_new| nor the personal residuals may be released.
   - Halting must depend on the transcript only. "Stop when no one is active" is unsafe: with D = {x_i} and D^{−i} = ∅ it gives TV = 1.
   - Personal odometer values V^(i) depend on x_i and cannot be published.
8. **Theorem 5a, the Ω claim.** LIL rules out overhead that is o(√(v log log v)) for all large v. It does not force Ω(√(v log log v)) at *every* v, since a ladder can favor chosen scales. Say "infinitely often". Also, "no constant slack Cδ" needs Cδ < 1.
9. **Theorem 1a, wording.** The summary says f₁ = G_{1.0}, but the verified example uses a 102-bin post-processing of it. My grid-based check with the continuous G_{1.0} also gives a violation (TV ≈ 0.706 > 0.683), so the claim appears true but is not what was verified. The printed constants 1.131589 and 1.648207 are rounded up, which gives gaps of −2e-8 and −8e-8. Round them down.

## Points checked that hold

- **Theorem 2, supermartingale.** Boundedness in [0, 2], homogeneity, convexity and the Blackwell step are all correct for singular pairs. R_t is F_{t−1}-measurable, which is exactly what the argument needs.
- **Theorem 2, stopping.** For T ≤ ∞, bounded martingale convergence and dominated convergence suffice. (q − λp)₊ is used at the limit, so S_∞ never needs to be defined.
- **Theorem 2, full curve.** The filter's choices do not depend on λ. The bound therefore holds for all λ ≥ 0 at once, and duality gives T(P, Q) ≥ F for every α.
- **Lemma 3.1 and the QUERY step.** The mixing over v is valid by Tonelli. Independence of internal coins makes the conditional law of a_j depend only on h_j. Measurable selection is fine on standard Borel spaces.
- **Theorem 5a, main claim.** The expansion of ε_{G_√v}(δ) is correct, and LIL along 4^k has limsup exactly 1.

## `verify.py`

It runs cleanly (exit 0, about 9 s). Tests 1, 3 and 4 are meaningful, and I reproduced the Test 1 pure-DP and KOV numbers independently. The suite misses all three major errors:

| Test | Problem |
|---|---|
| 2 | Does not test the Theorem 1b construction; it runs a different, Gaussian example |
| 5 | Uses one fixed pair (P, Q), so it cannot detect M1. It prints "EXACT ZERO SLACK" for Test 5a although the gaps are −5.9e-4 to −3.9e-3; only Test 5b is tight |
| 6b | A tautology: it hard-codes the pair [(1,0),(0,1)] and asserts TV = 1. It never computes LS, which hides M3 |
| 7 | Tries one stopping rule and checks validity only, never the overhead, which hides M2. It is described as exact but uses a 240-point grid |

## Novelty assessment

I read the relevant sections of 2602.15815v2, 2602.06756v1 and 2309.05901v2. For Koskela et al. and Rogers et al. I checked the theorem statements by text search. For Smith–Thakurta, Whitehouse et al. and the remaining papers I relied on abstracts, search summaries or the papers above.

| Claim | Status | Prior work |
|---|---|---|
| Natural f-DP filter is unsound | **Known** | Tran et al. Prop. 3.2; Regehr et al. Cor. 1–4 |
| Pure DP is safe for 2 steps and fails at 3 | **Known** | Regehr et al. Cor. 2. The explicit G₂ and KOV numbers are new but incremental |
| Thm 1c (meet criterion) | **Known** | Two-step case of Regehr et al. Lemma 1 / Thm 6. Tran et al. Thms 3.6 and 3.8 give a related criterion |
| Thm 1b (Ω(log 1/δ\*) lower bound) | **Appears new** | Complements the polylog *upper* bound in Regehr et al. Thm 9 |
| Thm 2 (residual filter) | **Known** | Regehr et al. Thm 1 ("residue filters"): same condition U(B,L) ⊕ L ⪯ B, including infinite length. The supermartingale proof and transcript-dependent R_t are modest additions |
| Cor 2.1(1) (GDP filter) | **Known** | Koskela et al. (2209.15596); Smith–Thakurta (2210.17520) |
| Thm 3, adaptive spawning | **Essentially known** | Haney et al. Thm 3.4: any valid f-DP filter is valid concurrently (finite communication). Combine with residue filters |
| Thm 3, refunding | **Appears new, but false as stated** | The M1 repair could be a real contribution |
| Thm 4a (individual filter) | **Gaussian case known** | Koskela et al. Thm 12. The claim to remove the Feldman–Zrnic conversion loss belongs there. The general f-DP and concurrent form is a direct extension |
| Thm 4b | **Folklore** | The standard motivation for smooth sensitivity and Propose-Test-Release |
| Thm 5a (odometer lower bound) | **Phenomenon known** | Rogers et al. (2016) Thm 6.1 has the √(log log) separation. The "supremum equals 1" Gaussian form is a clean sharpening |
| Thm 5b ("first concurrent odometer") | **False priority claim** | Haney et al. Thm 3.6 gives concurrent f-DP odometers. Whitehouse et al. have stitched odometers |

**Most promising new material:**
1. the Theorem 1b lower bound, especially if proved for fixed ε\* and compared with Regehr et al. Thm 9;
2. a corrected refund rule using certified public residuals;
3. the repaired odometer that uses the unspent residual;
4. the single supermartingale proof covering adaptivity and concurrency together.

## Required changes

1. Fix or remove CLOSE & REFUND (M1), and remove refunds from Theorem 5b until that is done.
2. Remove "LIL-optimal", or prove the residual-aware version (M2).
3. Replace the Theorem 4b example (M3).
4. Cite and compare with arXiv 2602.15815, 2602.06756, 2309.05901, 2209.15596 and 2210.17520. Rewrite the summary, the comparison table and the verdict line accordingly.
5. Make the minor corrections above.
6. Add tests for refunds across several neighboring pairs, odometer overhead as V grows, a computed LS, and the literal Theorem 1b construction.

## Sources

- [Regehr et al., 2602.15815](https://arxiv.org/html/2602.15815v2)
- [Tran et al., 2602.06756](https://arxiv.org/html/2602.06756v1)
- [Haney et al., 2309.05901](https://arxiv.org/html/2309.05901v2)
- [Koskela et al., 2209.15596](https://arxiv.org/abs/2209.15596)
- [Smith–Thakurta, 2210.17520](https://arxiv.org/pdf/2210.17520)
- [Rogers et al., 1605.08294](https://arxiv.org/abs/1605.08294)
- [Whitehouse et al., 2203.05481](https://arxiv.org/abs/2203.05481)
