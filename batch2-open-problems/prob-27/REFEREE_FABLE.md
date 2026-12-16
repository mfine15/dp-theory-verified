# Referee Report: Batch-2 Problem #27 (Poly-Time DP Euclidean Clustering)

**Files audited (unmodified):** `SOLUTION.md` (sha256 `37403b76…`), `verify.py` (sha256 `4b8f80c4…`).
**Date:** 2026-12-16

## Verdict: MAJOR REVISION

| Aspect | Finding |
|---|---|
| Privacy | I could not break it. Theorem 2.3, Lemma 3.1(1), Lemma 3.2(1) and Theorem 2.4 privacy are correct in both add/remove directions, including empty and collocated data. |
| Theorem 1 utility | Correct in structure. The constants 2w\*+1 and 4w\*+1 follow. Several steps are false or unjustified as written; all have local repairs. The theorem must also restrict ε. |
| Theorem 2 | Argument sound for fixed γ and n large enough. False as stated for unrestricted γ, and one step does not follow from its stated hypotheses. |
| Novelty | **Materially overstated.** The gap it says "we close" was already closed, the privacy theorem is a known argument, the 2w\*+1 k-median formula is in a paper it cites, and the lower bound is nearly a cited theorem. |
| `verify.py` | Passes as shipped, but two headline tests are uninformative. The end-to-end test fails on most other seeds, and does no worse when its core private steps are replaced by random junk. |

What survives as a contribution: explicit small constants (2w\*+1, 4w\*+1) for **high-dimensional Euclidean** k-median/k-means with **linear-in-k** additive error in polynomial time, through constant-radius clipping, a ring-net greedy stage, and a k-median lift that avoids the 2^z loss of Dupré la Tour et al. I found no paper through Dec 2026 stating that combination. It is a real but much narrower result than the one claimed.

---

## P0: must fix before any circulation

### P0-1. "We close the polynomial gaps" is false priority
Executive Summary item 4 claims to close the k^{1+Ω(1)} and d^{1/2+Ω(1)} gaps "simultaneously for both k-means and k-median in polynomial time". Prior work had this with O(1) ratio:

- **Chaturvedi–Nguyen–Xu (2009.01220):** k-means, additive O((k log²n log(1/δ) + k√(d log(1/δ)))/ε). The submission's own table lists this.
- **Dupré la Tour–Henzinger–Saulpic (2406.11649), Lemma F.1:** general (k,z)-clustering, so both objectives. Ratio O(1), additive k√d·polylog(n/δ)/ε, time k^{O(1)}·n log²n.

The table records the second paper only as "O(kθ) with JL radius √(2log(n/β))". It never resolves θ, which hides that the gap was closed in 2024.
**Fix:** claim only the explicit constants and the log-factor change.

### P0-2. Theorem 2.3 is the Gupta–Ligett–McSherry–Roth–Talwar argument, uncredited
The "Cumulative-Hazard Supermartingale Privacy Theorem" is billed as a key new ingredient giving "zero √k degradation". GLMRT (SODA'10, 0903.4510) already contains:

- Theorem 6.3 and Lemma 6.4 (set cover): the same normalizer ratio ∏(1+(e^{ε'}−1)p_i), the same good/bad transcript split, and the same conclusion independent of the number of rounds.
- Theorem 8.3 (submodular CPP): the fractional-gain version, with (ε'(e−1)ln(e/δ), δ)-DP. This is Stage 2's mechanism with nearly the same constant (e−1 ≈ 1.72 against 1/(1−e⁻¹) ≈ 1.58).

Jones–Nguyen–Nguyen Lemma 4.1, Chaturvedi–Nguyen–Xu Lemma 6.2 and Dupré la Tour et al. Lemma F.2 already transfer it to clustering. GLMRT is cited here only for local search, in §5.2.
**Fix:** present Theorem 2.3 as a clean restatement with a slightly sharper constant, and cite all four. Also cite Chaturvedi–Nguyen–Zakynthinou (2005.14717).

### P0-3. The k-median constant 2w\*+1 and its pipeline are in Jones–Nguyen–Nguyen
The submission says it improves "unspecified huge constants (~10⁴)" to 2w\*+1+η. JNN (2008.12388), in the proof of Lemma 4.7, states cost
**(2M + 1 + (M+1)·O(ε))·OPT + O((M k∆/ε_p)(… + ln n · ln(e/δ_p)))**
for any black-box M-approximation, and quotes the factor 6.35 in its introduction. Its method also matches: thresholds processed small to large, exponential-mechanism coverage with the GLMRT analysis, snapping to the bicriteria set, Laplace counts, then a black-box solver.

JNN works in a finite metric with candidate set V. The delta here is making it polynomial-time in high-dimensional Euclidean space. The table lists JNN as just "O(1)".
**Fix:** state the JNN bound and describe the delta. Source or remove "~10⁴"; the only such constant I can trace is this paper's own Γ₀ = 20,997.

### P0-4. Theorem 2 is nearly Peter–Tsfadia–Ullman Theorem 7.5
PTU (2307.07604, COLT'24) prove for (k,z)-clustering that, unless k is exponentially large in d/λ^{2/z},
ξ ≥ 2^{−O(z)}·k√(d/λ^{2/z}) / log^{1.5}(kd/(βλ^{2/z})).
At z=2 this is k√(d/λ); at z=1 it is k√d/λ. Those are exactly Theorem 2's γ-dependences. The table describes PTU only as "matching O(1)".
**Fix:** say plainly that Theorem 2 removes the log^{1.5} factor, makes 1/ε explicit and gives a short Gaussian proof, under stronger conditions on n, d and γ.

### P0-5. `verify.py` does not support its headline claims
My runs used a copy; the original was not touched.

**(a) Test 4 never exercises the k-means lift.** I logged every call. All 9 calls returned *all-zero centers*: τ = 70.5 against a largest cluster of 50 in the scaling runs, and τ = 68.9 against 60 in the edge case. The printed ratios 2.305, 1.142, 0.570, 0.286 are a constant (the cost of outputting 0) divided by √d. The line "Optimal sqrt(d) scaling … verified" is unsupported for p=2.

**(b) Test 5 depends on its seed and cannot detect a broken algorithm.** Over 40 seeds (2026–2065), same assertions:

| Variant | Suite passes | Per-benchmark passes out of 40 (means ×3, median ×3) |
|---|---|---|
| Shipped code | **17/40** | 40, 39, 38, 26, 37, 34 |
| Stage 1a replaced by random centers | 19/40 | 40, 39, 39, 24, 39, 33 |
| Stage 2 replaced by uniform picks | 12/40 | 37, 37, 39, 22, 37, 31 |
| **Both replaced by junk** | **21/40** | 40, 39, 40, 27, 39, 35 |

The shipped seed 2026 passes; most others do not. Replacing both private selection stages with data-independent noise does no worse.

**(c) Test 5 does not run the algorithm in the paper.**
- d₀=3 and d'=6 are hard-coded rather than JL dimensions.
- There are 4 scales starting at radius 2, not L+1 starting at 10.
- The ring net is 30 random directions per center.
- k' = 2k rather than ⌈k ln(Γ/η)⌉, and the threshold grid is arbitrary.
- k-means uses ε = 10.

**(d) Test 3 has little power.** Every reported hockey-stick value is 0. The shipped assertions still pass until ε₀ is inflated about **7.8×**. My hit-once process detects violations at 1.8–4.8×.

**(e) Test 2 never clips.** Reported distortion is exactly 0, so Lemma 2.1's tail bound is untested. **Test 6** checks an invalid example (see P1-6).

**Fix:** use n large enough that n_j ≫ τ, report pass rates over many seeds, add the ablations as negative controls, and stop calling Test 5 an end-to-end verification.

---

## P1: mathematical errors and unsupported claims

### P1-1. Theorem 1 is not proved for all ε > 0
ε₀ = ln(1+ε/B_δ)/M is linear in ε only for ε = O(log(1/δ)). At δ=10⁻⁶ the quantity ε·M/ε₀, claimed O(log(1/δ)), is 23.9 at ε=1, 60 at ε=100 and 11,963 at ε=10⁵. The Gaussian noise scales and the fixed "+2" and "+1" terms have the same problem. Theorem 2.4(2) already assumes ε ≤ ln(1/δ).
**Fix:** assume ε ≤ 1, or ε ≤ ln(1/δ) with the constant terms listed.

### P1-2. Ring-net existence step is false as written (Stage 2)
The proof says N_{c_j,ℓ} contains a point within ρ_ℓ/2 of c\*_m. The net is intersected with B(c_j, r_ℓ), and the nearest lattice point can fall outside when D_m is close to r_ℓ. With r=1, ρ=0.3, I measured a worst distance of 0.180 in d=2 and 0.175 in d=3, against the claimed 0.150.
**Fix:** intersect with B(c_j, r_ℓ + ρ_ℓ/2), or round toward c_j and accept ρ_ℓ. Constants absorb either.

### P1-3. Wrong Gaussian tail in Theorem 2.4(1)
τ/4 = σ√ln(8m/β), but the proof bounds the event at σ√(2 ln(8m/β)).

| m, β | True failure, any cluster | Claimed (β/2) |
|---|---|---|
| 10, 0.05 | 0.064 | 0.025 |
| 100, 0.01 | 0.075 | 0.005 |
| 1000, 0.01 | 0.203 | 0.005 |

**Fix:** τ := 4σ√(2 ln(8m/β)), or use the event |ν_j| ≤ √2·τ/4, under which the remaining steps still hold.

### P1-4. Lemma 2.1(2) has a gap for k-median
The proof uses cost(ΠX; ΠC\*) ≤ (1+η)OPT and cites item (1). Item (1) controls *partition* cost with the optimal center in projected space. For p=2 that center is Πc\*. For p=1 the projected 1-median is not Πc\*, so the inequality goes the wrong way.
**Fix (one line):** let u_j be the optimal projected centers of the clusters. Projection onto the ball is 1-Lipschitz, so OPT(Ỹ) ≤ Σ‖Proj(Πx_i) − Proj(u_j)‖ ≤ cost(ΠX; 𝒫\*) ≤ (1+η)OPT(X). This covers both p and does not need event E.

### P1-5. Theorem 2 hypotheses and range
- **False implication.** The proof says δ ln(1/δ) ≤ ε/(16C₂√d₂) is "satisfied since δ ≤ 1/(200n²) and d₂ ≥ 1". It is not. At k=1, p=2, C₂=1, ε=1, testing m over powers of ten, it fails at m ≤ 100 for γ=1, m ≤ 1,000 for γ=100, and m ≤ 10,000 for γ=10⁴. In general it needs nk ≳ γ^{1/p} log n.
- **Unbounded γ.** The final bound is c·km − 1, and m = ⌊r√d₂/(4ε)⌋ is 0 once γ^{1/p} ≳ √d/ε. "For every γ ≥ 1" must become an explicit range with km ≥ C.
- **Inconsistent statements.** The summary has d ≥ C log(nk/ε), δ ≤ 1/(100n²). The body has d ≥ C₀ log(k/(εδ)), δ ≤ 1/(200n²).
- **Adjacency.** Step 2 replaces a record. Under add/remove DP that costs (2ε, (1+e^ε)δ), so the stated constants hold only for substitution.
- **Constant slip.** With |S_zero| ≥ (1/9)Σ as written, the S_zero part gives km/144, not km/72. The correct 2/9 (from ‖·‖² ≤ 9/4) restores km/72.

### P1-6. "Tightness" and "exact structural barriers" are not established (§5.2)
- The example y=±1, C\*={±2} is invalid: OPT₂({−1,+1}) = 0, so C\* is not optimal. `verify.py` Test 6 certifies the same invalid instance.
- A valid witness for the *intermediate* inequality: points 4a±1 for a = 1..k, C\* = {4a}, bicriteria cells {4a+1, 4a+3}. The ratio Σn_r d(μ_r,C\*)²/OPT tends to 4 as k grows.
- Even that does not show the *pipeline* loses 4w\*+1. On this instance, centers at the cell means cost about OPT.
- Barriers 1 and 2 are heuristics. The FORC'26 hardness is for coresets with α = Θ(1/d²) in ℓ₂ and says nothing about w\*+η clustering at constant η.

**Fix:** retitle as "limitations of our analysis".

### P1-7. "Strictly improving" over k log²n is false in general
The comparison k log k · log n · loglog n < k log²n needs log k < log n / loglog n. By base-2 arithmetic that is k < 25 at n=10⁶, k < 69 at n=10⁹ and k < 181 at n=10¹². For k = n^{Ω(1)} the new term is *worse* by a loglog n factor. The η prefactor is an accounting trade against the η⁻² term.

### P1-8. The non-private baselines are stale, so 5.82 and 24.65 are out of date

| Objective | Used (2022) | Current | γ becomes |
|---|---|---|---|
| Euclidean k-median | 2.406 | 2+ε (2503.10972); **1.71955** (Byrka et al., 2610.31229) | 5+η; **≈ 4.44** |
| Euclidean k-means | 5.912 | 4+ε (Charikar et al., STOC'26); 3.694 (2607.14654); **11/3+ε** (2610.31229) | 17; 15.8; **≈ 15.67** |

The "(4+ε) dual-fitting solvers" in Theorem 1 have no citation at all.

### P1-9. Errors in the literature table
Every cited arXiv ID resolves to the intended paper. The contents are less reliable, and **no titles are given anywhere**.

| Row | Problem |
|---|---|
| Cohen-Addad et al. KDD'22 (2206.08646) | Listed as **O(1)**. The abstract states **O(d^{3/2} log n)·OPT** + O(kd² log²n/ε²). |
| Jones–Nguyen–Nguyen (2008.12388) | Listed k polylog + k√d. Its k-means bound is k log n + **d^{0.51}k^{1.01}**; k-median ratio is 2M+1. |
| Ghazi–Kumar–Manurangsi (2008.08007) | Listed k·d^{1/2+a}. Theorem 13 gives **k√d** + k^{O_α(1)} with ratio w(1+α), so w\*+η at near-optimal error is known when d ≥ poly(k). |
| Kaplan–Stemmer (1804.08001) | Listed k^{1.5}d^{0.51}+k². Their table gives **k^{1.01}d^{0.51}+k^{1.5}**. |
| Dupré la Tour et al. (2406.11649) | Omits k√d·polylog, and its second result: w\*(1+α) for k-means, w\*(2^z+α) in general. |
| Epasto–Mukherjee–Zhong (2307.07449) | Now published: AISTATS 2026, PMLR 300. |
| Cohen et al. (2608.27896) | NeurIPS 2026; additive k^{2.5}√d up to polylog at constant ε. |
| Cohen-Addad et al. NeurIPS'22 | Paper confirmed. I could not confirm "Oral"; the NeurIPS site lists a poster. |

**Confirmed:** PTU (COLT'24), Dupré la Tour et al. (ICML'24 Oral), Ghazi et al. (FORC'26; ℓ∞ at k=3, ℓ₂ at Θ(1/d²)), Humphries–Lin–Yekhanin (2606.00342), STOC'22 baseline (2204.04828), MMR Theorem 1.3 (1811.03195).

**Missing:** Nguyen, "A note on differentially private clustering with large additive error" (2009.13317), the standard route to w\*(1+α); GLMRT as a clustering baseline (6·OPT + k² log²n); 2005.14717; 2503.10972; 2607.14654; 2610.31229.

---

## P2: smaller corrections

1. **Worst-case runtime of Lemma 2.2 / Stage 1a.** The DFS bound is correct and worst-case: N_j is increasing in j and the tree has at most d'·A^{d'} nodes. The *sampler* is not worst-case, because its zero bucket uses rejection sampling, which is only expected polynomial time. Replace it with a uniform rank in [|Λ|−|Exc|] and unranking against the sorted excluded list. "Exact" also assumes real arithmetic on e^{ε₀q}; say so.
2. **Boundary mismatch.** Points with d(z,C) = 8r_ℓ exactly are declared eligible, but the sampler deletes the closed ball. Such lattice points exist (2, 4, 8 of them in d=1, 2, 3). Privacy and utility survive; the claim of sampling the declared distribution "exactly" does not.
3. **C₀ ⊂ B(5) is false.** Λ_r fills the cube, whose corners have norm 5√d₀' (49 for k=10, β=0.1, C_JL=1). On the good event centers have norm ≤ 15, so d_m ≤ 20 rather than 10. The proof still closes since 20 < 160.
4. **Binary search can return nothing.** If every tested midpoint fails, index Q is never run and C₀ is undefined. Initialize it or run Q explicitly.
5. **Γ = 3Γ₀+3** is not valid up to η < 1/4; I get about 4.5Γ₀ at the endpoint. It holds after η is rescaled. The bound OPT(X) ≤ (1+O(η))OPT(Ỹ) is used but never stated.
6. **Substitution adjacency.** The stage budgets sum to (ε,δ) for add/remove only. Theorem 1 claims both, so state the halved parameters.
7. **π in Theorem 2.3** is fixed, but Stage 1 uses a scale-dependent π_ℓ. Allow history-dependent π_j; the proof is unchanged.
8. **log(1/δ₁)** equals log(4B/δ), with B ~ loglog n. It is not O(log(1/δ)) for constant δ.
9. **Runtime** is polynomial in 1/β as well; the Stage 1a bound omits this. "Explicit" also deserves a caveat: at η=0.1, k=10, C_JL=1, log₁₀|𝓕| is about 6,000 (p=1) and 8,800 (p=2).
10. **Failure probability** is never totalled across stages, and the black-box solver's own failure probability is ignored.
11. **Draft text inside the proof of Theorem 2:** "Wait: could two centers…", "Crucial pigeonhole check!", repeated "!!", and an inequality stated and then replaced mid-parenthesis. Rewrite.

---

## Line-by-line outcome

| Item | Result |
|---|---|
| Lemma 2.1(1) | Correct citation of MMR Theorem 1.3 |
| Lemma 2.1(2) | p=2 correct; p=1 gap (P1-4). χ² constants 2.075 and 2.883 check out |
| Lemma 2.1(3) | Correct |
| Lemma 2.2 | Correct: covering, packing, DFS count |
| Theorem 2.3, D'→D | Correct; pure e^{ε₀M} |
| Theorem 2.3, D→D' | Correct; E[W_K] ≤ 1 and Markov give exactly δ |
| Theorem 2.4(1) | Privacy correct; utility needs P1-3 |
| Theorem 2.4(2) | Correct, including the martingale bound and privacy when n̂ < n |
| Lemma 3.1 privacy | Correct. After the first hit, ‖x\*−z‖ > 7r_ℓ, so later contributions are 0 |
| Lemma 3.1 utility | Correct. 129^p, 4·33^p, Γ₀ = 393 and 20,997 all reproduce |
| Stage 1b | Correct after P2-5 |
| Stage 2 / Lemma 3.2 | Telescoping privacy correct; greedy recursion correct; net existence needs P1-2 |
| Stage 3 | 2w\*+1 and 4w\*+1 both reproduce |
| Stage 4 and budgets | ε and δ fractions each sum to 1 |
| Theorem 2, Steps 1–3 | Correct for fixed γ and n ≥ C, after P1-5 |

## Independent stress tests
- **Hit-once process**, exact hockey-stick, 5 (ε,δ) pairs, up to 8,000 rounds: no violation in either direction.
- **1,500 random adaptive instances** with fractional contributions and cumulative sum ≤ M, full tree enumeration: 0 violations in either direction.
- **SRF-MP utility** with random choices among all θ-suboptimal options, 120 instances in R²: 0 violations of the size or cost bound; largest cost/bound ratio 0.043.
- **`python3 verify.py`**: exit code 0 in about 11.5 s.

These are small-instance checks. They support the proofs but do not replace them.

## Order of work
1. Rewrite the abstract, item 4, "Key New Technical Ingredients" and the table (P0-1 to P0-4, P1-7 to P1-9).
2. Rebuild Tests 4 and 5 with negative controls and multi-seed reporting (P0-5).
3. Apply the proof repairs (P1-1 to P1-5).
4. Relabel §5.2 and fix or remove the tightness example (P1-6).
5. Clear the P2 list.

With these done, I would consider the narrower result for acceptance at a venue such as ICALP, ESA or COLT. I would not support it at STOC, FOCS or SODA unless the w\*+η question is resolved.
