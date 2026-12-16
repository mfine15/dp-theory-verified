# Round-2 Referee Report: Batch-2 Problem #27 (Poly-Time DP Euclidean Clustering)

**Referee:** `claude-fable-5-2`. **Date:** 2026-12-16.
**Files audited, not modified:**

| File | SHA-256, same before and after |
|---|---|
| `SOLUTION.md` | `f7c7d3ab7c576e748f27238398e359ccac6a63f385c405e4cc647c425f657238` |
| `verify.py` | `fd4b474f4aeaf623034e004840833a5c008a8be6dc321cc5251016c0940077f0` |
| `REFEREE_FABLE.md` | `68d35b2993063fcac17c145bb412662d165f7f255e2d2a15b7e5ca24d382784a` |
| `REVISION_NOTES.md` | `6f63e64fbafa73392fec5b4a4d815334b653656c78f8c277e9188bbd393b69ba` |

All experiments ran on a copy.

## Verdict: MINOR REVISION

**Theorems 1 and 2 stand. I found no P0 and no error that changes either statement's constants.** Every Round-1 proof gap has a correct repair. The paper is not acceptable as is, because three P1 items remain:

| ID | Remaining P1 | Where |
|---|---|---|
| **R2-P1-1** | Test 4 does not verify √d scaling. Its k-means excess is **linear in d**, and its k-median half passes with a lift that never sees the data. The notes claim the opposite. Round-1 P0-5(a) is **not fixed**. | `verify.py` Test 4, `REVISION_NOTES.md` |
| **R2-P1-2** | The k-median lift with no 2^z loss is presented as this paper's advantage. Two papers it cites already do it, and neither is credited for it. | `SOLUTION.md` contribution 2, Theorem 2.4 |
| **R2-P1-3** | The claimed improvement over Chaturvedi–Nguyen–Xu uses numbers that are wrong for every allowed β, and it disappears at matched failure probability. | `SOLUTION.md` contribution 3 |

All three are fixed by editing text or tests. No theorem needs to change, which is why this is not a major revision.

---

## Remaining P1 items

### R2-P1-1. Test 4's "genuine √d scaling" is false
The notes say the k-means ratio "stays in a constant band (confirming true √d scaling: 0.113 → 0.790)". That is a 7× rise. The quantity is already divided by √d, so a √d law would give a flat line.

**k-means (p=2).** I measured the raw excess at the suite's own parameters:

| d | Raw excess | Excess / √d | Excess / d |
|---|---|---|---|
| 10 | 4.09 | 1.29 | 0.409 |
| 40 | 15.6 | 2.46 | 0.389 |
| 160 | 66.4 | 5.25 | 0.415 |
| 640 | 266.6 | 10.5 | 0.417 |

With n_j = 450 fixed, the excess is k·d/(ρ·n_j) = 0.427·d, which matches. The only growth assertion is one-sided (`last/first > 0.4`), so it cannot reject faster growth. The suite still passes when I inflate σ_s by (d/10)^0.25.

**k-median (p=1).** Same normalization as the suite:

| d | Lift | Output all zeros | Lift run with no data | Mean cosine to true center |
|---|---|---|---|---|
| 10 | 0.361 | 3.07 | 2.98 | 0.99 |
| 40 | 0.637 | 1.53 | 1.64 | 0.92 |
| 160 | 0.571 | 0.766 | 0.875 | 0.64 |
| 640 | 0.379 | **0.383** | 0.469 | 0.35 |

- At d=640 the lift does no better than outputting zero. The flat band is the trivial cost divided by √d, which is the exact Round-1 defect moved from p=2 to p=1.
- I replaced the scaling-loop lift with one that receives **no data**. Test 4 still passes, because `vec_norm(c) > 0.15` is satisfied by noise.

**The theorem itself is fine.** The √d law is worst-case over cluster size. When I maximize over n_j, sup excess/√d per cluster is 4.24, 4.66, 4.63, 4.59, 4.64 for d = 160, 640, 2560, 10240, 40960.

**Fix:**
1. For each d, maximize over n_j, and assert a two-sided band or a fitted slope near 1/2.
2. Use p=1 cluster sizes where the lift clearly beats zero, and assert that it does.
3. Add a data-free negative control.
4. Correct the claim in the notes and in the printed output.

### R2-P1-2. The lossless k-median lift is prior art
Contribution 2 says "our parallel DP-PGD k-median lift … lifts directly to B₂^d(1) with zero multiplicative loss, avoiding the 2^z loss" of Dupré la Tour et al. The comparison with that paper is true. The idea is not new:

- **Ghazi–Kumar–Manurangsi (2008.08007), Appendix D.1:** Algorithm 10 projects, clusters in low dimension, then runs a private center-finder on each cluster. Corollary 55 supplies it for every p ≥ 1 through Bassily–Smith–Thakurta private ERM, with additive error √d·polylog(n/(δβ))/ε.
- **Nguyen (2009.13317), Theorem 4, step 5:** uses "the private convex empirical risk minimization algorithm" to find the 1-median of each cluster separately.

Bassily–Smith–Thakurta is not in the references. Round 1 missed this too: it listed the lift among the surviving contributions, and I withdraw that.

**What is new in Theorem 2.4(2):** explicit logs, √(d log(1/δ)) + √(log(m/β) log(1/δ)), in place of a polylog, and one self-contained parallel analysis covering empty and collocated clusters.

**Fix:** credit both papers and BST'14 in contribution 2, Theorem 2.4 and §6. Claim only the sharper log factors.

### R2-P1-3. The comparison with k log²n is wrong as written
- **The numbers drop β.** The text gives the condition log(k/β) ≪ log n/loglog n, then quotes k < 25 (n=10⁶) and k < 69 (n=10⁹). Those are bounds on **k/β**. Since β < 1/2, the real limits are k ≤ 12 and k ≤ 34. At β = 0.05 they are k ≤ 1 and k ≤ 3. Round 1 supplied the figures for a β-free comparison. They do not transfer to the revised condition.
- **Failure probabilities differ.** CNX Theorem 1.1 holds with failure probability polynomially small in n. At β = n^{−c}, log(k/β) = Θ(log n), so the new term is *worse* than k log²n by a loglog n factor for **every** k, apart from the η trade.

**Fix:** state that any gain needs constant β and small k, correct the figures, and disclose the failure-probability mismatch. Deleting contribution 3 would also be fine.

---

## Remaining P2 items

**Proof text**
1. **Regression from the P2-3 repair.** Lemma 2.1(3) is stated only for centers in B(5), but Stage 1b now applies it to C₀ ⊂ B(15). The proof never uses the ball, so state it for every finite set in ℝ^{d'}. The lemma also assumes η < 1/4 while Stage 1b uses η₀ = 1/4; write η ≤ 1/4.
2. **Theorem 2.4(2), high-probability part.**
   - The bound (1/T)Σ‖z‖² ≤ 2dσ² + 2σ²ln(4m/β)/T is not valid at the stated probability. For χ² with 50 degrees of freedom and ln(4m/β) = 50, the tail is 7.9e-20 against 3.9e-22 allowed. Using 3 ln in place of 2 ln fixes it.
   - The leftover term, about R·ln(4m/β)/(T√(dρ)), is never absorbed. When ln(4m/β) > T²d, use the trivial bound 2R·n̂ ≤ 2R√(dT/2ρ). The stated theorem survives.
3. **"Worst-case runtime" is not worst-case.** n̂ contains unbounded Laplace noise, and T = ⌈2ρn̂²/d⌉ grows with it. Say "with probability 1−β" or "in expectation", or truncate the noise and charge δ. Also keep the bound ρn̂²n. The looser ε²n̂³ behaves like log³(1/β)/ε as ε → 0, so it does not support a bound polynomial in (n, d, k, 1/β) alone.
4. **Boosting the solver.** Byrka et al. guarantee an *expected* ratio. Markov gives success probability about η for (1+η)w\*, so use O(log(1/β)/η) repetitions, not O(log(1/β)).
5. **Theorem 2 against PTU.** Also disclose that Theorem 2 needs an *expected*-cost guarantee, while PTU excludes algorithms that succeed only with probability β.
6. **Theorem 2 details.** Anchors at distance exactly 1/2 make closed 1/4-balls touch, so use open balls. For add/remove with ε in (1/2, 1], 2ε exceeds the theorem's range, so adjust the constant e^ε − e^{−ε} ≤ 3ε.
7. **Small items.** Lemma 2.2(4) ranks with weights B^{t−1}, which is *co*lexicographic. §5.1 uses the private n in r_L = η/n; use n̂. "Optimal" in Theorem 2.4 holds only up to √log(1/δ).

**Literature**

8. **Dupré la Tour et al. row.** "Thm 1" is Informal Theorem 1.1 (formally Theorem 4.3 and Corollary 4.4). Its additive error is missing; their Table 1 gives k^{O_α(1)} + k√d.
9. **Nguyen row.** "poly(k, d, 1/α)" is wrong. The additive term has exponent depending on α: poly(k/α)^{O(log(1/α)/α²)}, times d·polylog.
10. **Ghazi–Kumar–Manurangsi belongs in "Honest Positioning".** When d ≥ poly_α(k), their Theorem 13 gives ratio w\*(1+α), better than 2w\*+1 or 4w\*+1, at k√d·polylog additive error. The paper says this only in the table, item 4 and §5.2.
11. **Jones–Nguyen–Nguyen Lemma 5.3** extends their pipeline to k-means with factor O(2^{p−1}M(1+ε)^p). Cite it beside the 4w\*+1 claim. The contribution is the explicit constant, obtained through the Pythagorean step.

**`verify.py` and notes**

12. **Selective reporting in the notes.** They list four ablations but report only full and both-junk. The omitted results are Stage-1a-junk **39/40** and Stage-2-junk **28/40** and **25/40**. See the Test 5 section.
13. **Undisclosed scale.** Test 5 uses n = 24,000,000 (k-means) and 2,160,000 (k-median), on only 12 distinct points. Print n and the number of distinct points.
14. **Test 2 does not test the tail bound**, although its docstring and header say so. It uses R=1.5, d'=4 and asserts an arbitrary `< 0.25`. I checked the lemma's moment bound by numerical integration for d' = 2 to 32 and both p; it holds.

---

## Round-1 findings, point by point

| R1 item | Status | Evidence |
|---|---|---|
| P0-1 false priority | **Fixed** | Priority claims removed; CNX and Dupré la Tour et al. Lemma F.1 stated up front, matching the sources |
| P0-2 GLMRT credit | **Fixed** | Theorems 6.3 and 8.3 and Lemma 6.4 checked in 0903.4510; the constant (e−1) is right |
| P0-3 JNN credit | **Fixed** | 2M+1+(M+1)O(ε) is in JNN's appendix proof of Lemma 4.7; 6.35 is in its introduction |
| P0-4 PTU credit | **Fixed** | Theorem 7.5 quoted correctly; see P2-5 |
| P0-5(a) Test 4 | **Not fixed** | R2-P1-1 |
| P0-5(b) Test 5 seeds and junk | **Mostly fixed** | Robust on fresh seeds; no pipeline-level power on Stage 1a |
| P0-5(c) Test 5 labeling | **Mostly fixed** | Labeled a prototype; n not disclosed (P2-13) |
| P0-5(d) Test 3 power | **Fixed** | Violations detected at 2.8× to 4.0×, against 7.8× before |
| P0-5(e) Tests 2 and 6 | **Partly fixed** | Clipping now occurs and the witness is valid; tail bound still untested (P2-14) |
| P1-1 range of ε | **Fixed** | ε ≤ ln(1/δ) used consistently |
| P1-2 ring net | **Fixed** | See below |
| P1-3 threshold τ | **Fixed** | See below |
| P1-4 k-median projection | **Fixed** | See below |
| P1-5 Theorem 2 | **Fixed** | All constants re-derived |
| P1-6 §5.2 | **Fixed** | Retitled; witness valid |
| P1-7 k log²n comparison | **Not fixed; new error** | R2-P1-3 |
| P1-8 baselines | **Fixed** | 1.71955, 11/3+ε, 3+ln 2+ε and 4+ε confirmed in the sources |
| P1-9 literature table | **Mostly fixed** | P2-8 and P2-9 remain |
| P2-1 sampler | **Fixed** | Unranking correct |
| P2-2 strict boundary | **Fixed** | Eligibility and exclusion now match |
| P2-3 C₀ radius | **Fixed, with a regression** | P2-1 above |
| P2-4 binary search | **Fixed** | Exhaustively checked |
| P2-5 Γ | **Fixed** | 5Γ₀+1 suffices |
| P2-6 substitution | **Fixed** | Conversion correct |
| P2-7 history-dependent π | **Fixed** | It cancels in both directions |
| P2-8 log(1/δ₁) | **Fixed** | Kept explicit |
| P2-9 1/β and the size of 𝓕 | **Fixed** | See P2-3 for the separate runtime wording |
| P2-10 failure budget | **Fixed** | Sums to exactly β |
| P2-11 draft prose | **Fixed** | Section 4 is clean |

---

## Attack on the repaired mathematics

| Target | Result |
|---|---|
| **Lemma 2.1(2)** | Correct for p=1 and p=2. The projected centers u_j and the 1-Lipschitz step need no event E. |
| **Reverse OPT bound** | Correct. (1+η)/(1−η−2η³) increases on (0, 1/4] and equals exactly 40/23 at 1/4. |
| **Γ = 5Γ₀+1** | Correct. Required: 1,780 (p=1) and 95,095 (p=2). Supplied: 1,966 and 104,986. |
| **Ring net, radius r_ℓ+ρ_ℓ/2** | Correct. 24,000 random trials, d up to 40: distance never exceeds ρ/2 and the point never leaves the ball. Size bound (50Γ/η^p)^{d'} holds. The case D_m ≤ r_{L₂} leaves residual < 1. |
| **Omitted k·loglog n̂ term in ln\|𝓕\|** | Harmless. If η log n ≥ 1 the Stage 1a term absorbs it; otherwise log(1/η) ≥ loglog n and the Stage 2 term does. |
| **τ = 4σ√(2 ln(8m/β))** | Correct. Exact any-cluster failure for (m, β) = (10, .05), (100, .01), (1000, .01) is 1.2e-3, 2.0e-4, 1.8e-4, below β/4 each time. |
| **Unranking** | Correct. Every proper subset of two 9-point lattices checked: 0 errors. |
| **Strict d(z,C) > 8r** | Consistent with closed-ball exclusion. Later contributions of a hit point are 0, since its distance exceeds 7r. |
| **Binary search** | Correct and non-circular. All 4,083 outcome patterns for Q ≤ 10: at most B calls, C₀ always set, q\* ≤ q_opt. |
| **Budgets** | ε, δ and β fractions each sum to exactly 1. |
| **Lemma 3.1 utility** | Correct. Γ₀ = 393 and 20,997 and the 20·33^p·kθ₁ term reproduce. |
| **Stage 3 ratios** | 2w\*+1 and 4w\*+1 reproduce, giving 4.44 and 15.67. |
| **Substitution parameters** | (ε/2, δ/(1+e^{ε/2})) is correct, and ε/2 ≤ ln(1/δ') holds. |
| **Theorem 2, Steps 1–2** | Correct. The displayed truncation is valid because Z' is conditionally symmetric. |
| **Theorem 2, m ≥ 1** | Holds with c_γ = 1/12000 (value at least 1.06 for p=1). Nonempty γ range also forces d large when k/ε is near 1. |
| **Theorem 2, Step 3** | 2/9 and m/72 correct. Final constants: 1/24576 (p=2) and 0.000401 > 1/2500 (p=1). |
| **§5.2 witness** | Valid. An exact dynamic program gives OPT = 2k for k = 2, 5, 20, and the ratio is 4 − 3/k. |

## `verify.py` results

`python3 verify.py` exits 0 in 32 s. What each test establishes:

| Test | Assessment |
|---|---|
| 1 | Genuine |
| 2 | Genuine for the 1-Lipschitz step; tail bound untested |
| 3 | Genuine, with real negative controls |
| 4 | k-means centers are truly nonzero. **Both scaling claims are unsupported** (R2-P1-1) |
| 5 | Genuine for the pipeline against total junk, and for each stage alone. The full pipeline cannot detect a missing Stage 1a |
| 6 | Genuine |

**Test 5 on shipped seeds and 120 fresh seeds** (50000 to 50119, suite thresholds):

| Variant | k-means, shipped | k-means, fresh | k-median, shipped | k-median, fresh |
|---|---|---|---|---|
| Full pipeline | 40/40 | **120/120** | 40/40 | **120/120** |
| Stage 1a random | 39/40 | **120/120** | 39/40 | **120/120** |
| Stage 1a deleted (C₀ = {0}) | 39/40 | 120/120 | 40/40 | 118/120 |
| Stage 2 uniform | 28/40 | 72/120 | 25/40 | 81/120 |
| Both junk | 9/40 | 26/120 | 7/40 | 27/120 |

- This is a real improvement on Round 1. The pass rate no longer depends on the seed, no final center falls back to zero in the full runs, and both-junk clearly fails.
- The benchmark is too easy to need Stage 1a. The standalone control (39/40 against 0/40) is the only evidence for that stage, and the notes should say so.

---

## What is needed for acceptance
1. Rebuild Test 4's scaling check and correct the claim (R2-P1-1).
2. Credit Ghazi–Kumar–Manurangsi, Nguyen and Bassily–Smith–Thakurta for the lift (R2-P1-2).
3. Correct or delete contribution 3 (R2-P1-3).
4. Clear the P2 list. Items 1 to 4 and 12 matter most.

The surviving contribution is narrow but real: explicit constants 2w\*+1+η and 4w\*+1+η in high-dimensional Euclidean space, for all (k, d), with linear-in-k additive error in polynomial time, plus a log-free lower bound under stronger hypotheses. I found no prior paper stating that combination. My venue view is unchanged: ICALP, ESA or COLT level once these are fixed, not STOC or FOCS.

**Limits of this audit.** Proofs were checked by hand, with numerical checks on small instances. I read the relevant passages of the 11 main arXiv sources and confirmed title and authors for 8 more. I did not re-verify the proofs of cited results, and I did not run a fresh search for unlisted prior work.
