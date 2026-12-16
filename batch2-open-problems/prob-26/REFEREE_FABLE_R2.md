# Round-2 Referee Report: DP Open Problem #26

**Date:** 2026-12-16. **Reviewed:** `SOLUTION.md` (md5 `5de5dda6…`), `verify.py` (md5 `61db75f8…`), `REVISION_NOTES.md` (md5 `2ba32503…`), against `REFEREE_FABLE.md`. None of these files was modified.

## 0. Verdict: MINOR REVISION

**No P0 remains.** I re-derived every theorem that was added or changed and found no error that affects a stated result. All four Round-1 P0s are fixed.

Three statements about prior work are still wrong or unsupported, and one of them underlies a listed open question. Section 7 also claims tests that `verify.py` does not run. These are text edits or small test additions. No theorem needs to change. I would accept once R2-1 to R2-4 are fixed.

| Must fix | Where | Problem |
|---|---|---|
| R2-1 | lines 15, 30, 195 | An exponential-time algorithm is cited as polynomial-time |
| R2-2 | lines 9, 303 | "General-graph Ω̃(√n/ε) rate" is not a lower bound, and the document's own citation contradicts it |
| R2-3 | lines 15, 196 | The intermediate-δ upper bound √(log n·log(1/δ))/ε is not in the literature cited. **Round 1 introduced this error** |
| R2-4 | Section 7, `verify.py`, `REVISION_NOTES.md` | Claimed coverage that does not exist |

---

## 1. Round-1 findings: status

### P0

| Finding | Status | What I checked |
|---|---|---|
| **P0-1** false corollary and "e.g." range | **Fixed** | Both are deleted. Corollary 1 holds on its full interval: 0 violations of u ≥ ε in 100,000 random (α, n, ε). Corollary 2 and the two necessity examples are correct. |
| **P0-2** Prop 1.2b; one-vertex proof | **Fixed** | Retracted and replaced by the new Theorem 1.1 (Section 2.1 below). The PTR remark is now limited to separated packings, and the edit distance (3/2)·C(k,2) is right. |
| **P0-3** Theorem 2.3(2) | **Fixed** | The hybrid schedule gives 1/√γ. Proof and simulation both hold (Section 2.3). |
| **P0-4** undisclosed Part 2 prior work | **Fixed** | All five rows are attributed, in the table and in the text. I compared the statements with arXiv:2501.00926 Thm 18, 2407.17619 Thm 8.1 and 2409.17623 Cor. 5.8. Only refinements are claimed. |

### P1

| Finding | Status | Note |
|---|---|---|
| **P1-1** tightness at large ε | **Fixed** | Restricted to ε = O(1). The two-case mechanism is stated separately as needing known Δ. |
| **P1-2** a√Δ → √(aΔ) | **Fixed** | Proof correct; residual gap √a stated correctly (Section 2.4). |
| **P1-3** missing Part 3 prior work | **Mostly fixed** | All papers added. Thm 38 of 2611.06670 is understated (R2-5), and the Ω̃(√n/ε) wording remains (R2-2). |
| **P1-4** other false statements | **Fixed except one** | Old Thm 1.2(1) removed, Thm 3.3(2) corrected, "TIGHT" removed. The intermediate-δ gap was added with a wrong upper bound (R2-3). |
| **P1-5** weak `verify.py` | **Substantially fixed** | Every Round-1 mutation is now caught. New gaps are listed in R2-4. |

### P2

| # | Status |
|---|---|
| 1 Thm 1.3 constant | Fixed; statement and proof agree |
| 2 \|W\| = Δ | Fixed |
| 3 Neighbor relation | Fixed; sensitivity is 1 (insertion-only swap) and 2 (fully dynamic) |
| 4 Vertex count | Fixed (5, or 3 with no-ops) |
| 5 log(ε/δ) consistency | Fixed |
| 6 "Sparsifier" | Fixed |
| 7 Leftover vertices | Fixed and tested |
| 8 "Strictly worse" | Fixed (constant ε only) |
| 9 "Trees" | Fixed |
| 10 Tone and citations | Fixed. "SODA 2027" is gone, and the IDs, titles and authors of the added papers match arXiv |

---

## 2. Re-derivation of the new or changed results

### 2.1 Theorem 1.1 (one-vertex removal): correct
- **Steps 1–5.** The pointwise bound ρ ≤ ((k−1)/2)·Σ f_v, the (k−1)-edge group privacy with f_v ≤ 1/2, and the uniformity of v given T' all hold.
- **Step 6.** u·e^u < A, then t < n/(16α), then n−k+1 > n/2. Both error terms are at most 1/(4α), so β ≥ t/(4α). Finally (1−1/e)/8 = 0.0790 > 1/13.
- **Numerics.** Inequality (1) held in 720 exact settings, with n up to 60. These include δ > 0, using a mechanism that outputs the exact optimum with probability δ. The largest LHS/RHS was 0.93.
- Closed form (3) held against (2) at 200,000 random (n, α, ε, δ). The exact bound is always at least 2.0 times the closed form.

### 2.2 Theorems 1.2 and 1.3: correct
- **Theorem 1.2.** The new sufficient condition Nε/log₂N ≥ 6·2^(40α) does imply k ≥ 10 and λ > 40α.
- **Theorem 1.3.**
  - The restriction to |S| ≥ ⌈τ⌉ keeps the optimum feasible.
  - C(n,s) ≤ M_τ^s holds for s ≥ s₀, and the constants 4 and 6 add up.
  - I computed the end-to-end failure probability, with Stage 1 integrated numerically, in five settings where the bound is below ρ*. It was below 10^-169 each time.
- **Sharp law Θ(log(nε)/ε).** The upper and lower bounds match for constant α on the stated range. For an in-expectation α = 1 guarantee, take γ = 1/(nε), which costs only O(1/ε) more. One sentence should say this, because the lower bound is stated in expectation and the upper bound with high probability.

### 2.3 Theorem 2.3(2) (hybrid schedule): correct
- **Threshold count.** K ≤ K_max had 0 violations in 20,000 random (n, γ, D).
- **Privacy.** The composition total is at most 0.87ε, as claimed.
- **Error.** The bound γν + (3+γ)E + 2 covers j = 0, 1 ≤ j < K, and j = K.
- **Simulation through the geometric phase**, which `verify.py` never reaches:

| γ | Stream length | Halts | Geometric phase starts at halt | Violations | Closest approach to the bound |
|---|---|---|---|---|---|
| 0.5 | 184,818 | 6 | 2 | 0/4 | 2.58·E below |
| 0.2 | 354,353 | 10 | 5 | 0/4 | 1.75·E below |
| 0.1 | 746,028 | 17 | 10 | 0/4 | 1.40·E below |

### 2.4 Theorems 3.2 and 3.3: correct
- The linear split L_ds(η) + (L_ds(d) − L_G), the 2·Z_max and 2Δ bounds, and the simultaneous-orientation Schur test are all valid. The bound held on all 10 graphs I tested.
- **Free improvement (optional).** The terms −(2/n)diag(d) in the degree mismatch and +(2/n)diag(d) in −W(d) cancel exactly:

  > L_ds(d) − L_G = (2m/n)·I − (1/n)(d1ᵀ + 1dᵀ) + A_G.

  This removes 4√(aΔ), so the constant drops from 6+3√2 ≈ 10.24 to **2+3√2 ≈ 6.24**. I confirmed the identity numerically to 1e-11.
- Theorem 3.3(1) stays inside the (a, Δ) class. In Theorem 3.3(2), K = min(n, ⌊(e^ε−1)/δ⌋) gives a strict contradiction.

### 2.5 Theorems 2.2, 3.1 and Proposition 2.1
Correct, apart from the constant in R2-6.

---

## 3. Remaining issues

### R2-1 (P1). An exponential-time algorithm is called polynomial-time
Lines 15, 30 and 195 say arXiv:2508.02182 gives a **polynomial-time** pure-DP, α = 1 algorithm with error O((1+1/ε)√n). The paper says the opposite. It describes this result (Thm 1.7, Algorithm 10) as "randomized response … together with brute-force, **exponential time** search", and the algorithm loops over every S ⊆ V.

This matters because line 195 uses it as the polynomial-time baseline for open question (i).

**Fix:** call it exponential-time, one-round, ε-LEDP, and remove it from the polynomial-time list.

### R2-2 (P1). "The general-graph Ω̃(√n/ε) rate" is not a lower bound
- Lines 9 and 303 use Ω̃(√n/ε) for general-graph spectral error. The document also cites Fan et al. (2607.18846), whose upper bound Õ((nΔ)^(1/4)/√ε) is at most Õ(√(n/ε)), up to an additive Õ(1/ε).
- For 1/n ≪ ε ≪ 1 that is smaller than √n/ε by about √(1/ε) up to logs, so the Ω̃ claim is false there.
- Fan et al. call √n/ε a "baseline", and the lower bound they prove is Ω(√n) at constant ε.

**Fix:** write "the Õ(√n/ε) Gaussian baseline", or "the Ω(√n) barrier at constant ε".

### R2-3 (P1). The intermediate-δ upper bound is unsupported
Lines 15 and 196 give O(√(log n·log(1/δ))/ε).
- Dinitz et al. (2308.10316, Theorem 19) prove √(log n·**log(n/δ)**)/ε, which is never below log n/ε.
- Their local result (Corollary 15) is log n·√log(1/δ)/ε.

**The formula came from my Round-1 report (P1-4), so this is the referee's error, not the author's.** I do not claim the bound is impossible, only that no cited source proves it.

**Fix:** state the gap as Ω(log(1/δ)/ε) versus O(log n/ε), the latter from Theorem 1.3.

### R2-4 (P1). Verification claims that are not true
I ran 22 mutations. All Round-1 mutations are caught; changing the Theorem 1.3 slack is caught by the n = 200 check, though not by the n = 10 one. However:

| Claim | Reality |
|---|---|
| The rising stream crosses "both additive and geometric phases" (`REVISION_NOTES.md`, code comments) | It stops at 60,000 = 3.17·D. The geometric phase starts at D/γ = 94,774. Deleting the geometric step, or making it 5 times too large, **still passes**. |
| Part 2 is tested on "both random and adversarial plateau streams", 25+ runs per γ (Section 7, item 6) | No random stream is tested. The 25 runs per γ all use the plateau. The rising stream is 10 runs at γ = 0.2 only. |
| The measured ratio 3.82 verifies "genuine 1/√γ scaling" | On the plateau the output stays at 0, so the "error" is just τ₁−1. The ratio checks the formula for D, not the mechanism. |
| Theorem 1.3 tests "both τ ≤ 1/ε and τ > 1/ε branches" (Section 7, item 3) | The "output V" branch and Stage 1 are never run. |
| The docstring says it verifies "every … inequality, mechanism … in SOLUTION.md" | Section 7 is more modest; the docstring should match it. |

The (6+3√2) constant is also barely tested: replacing it by 2.0 still passes. That is not an error, only slack.

**Fix:** lengthen the rising stream past 5·D/γ, for example γ = 0.5 and T ≈ 200,000. Add a Stage-1 and "output V" test. Correct the wording. Also remove the leftover working notes in Check 7, such as "Use eps_cross = 2.0? No, keep…", and the meaningless assertion `B1 >= 2.0 * E1 + 2.0 - 1500.0`.

### R2-5 (P2). Theorem 38 of arXiv:2611.06670 is understated
The document credits it with "Ω(n) for constant γ on weighted stars". It actually proves Ω((1−γ)·min{n^(3/2)/ε, n/(εγ)}) on weighted graphs, so Ω(**n/ε**) on weighted stars at constant γ. The novelty claimed for Theorem 3.1(a), unweighted graphs with Δ = 1, is unaffected. Fix it at lines 17, 46 and 309.

### R2-6 (P2). Small corrections
1. **Theorem 2.2, constant.** The proof says ε' = rε ≤ 1/5. That fails for ε ∈ (1/5, 1], where r = 1 and ε' = ε. The constant 1/9 drops to 0.067 at ε = 1. The Ω(·) statement survives; write "ε' ≤ 1" and use 1/15.
2. **Theorem 3.3(2), constant.** The proof gives β > d/4 for the "probability ≥ 1/2" version. For the expected-error version, Markov's inequality gives d/8.
3. **Theorem 3.1(a), quantifier.** "In expectation" must mean E[max over S of (error − γ·w_G(S))] ≤ β, because the sets I₀ and I₁ depend on the output.
4. **Corollary 3.2a(2).** State that Fan et al. is (ε,δ)-DP while Theorem 3.2 is pure DP. This favors the paper.
5. **Line 427, "matching the 1/(e^ε+1) decay".** The two bounds are consistent, not matching. Say "consistent with".

---

## 4. Novelty check

- **Densest subgraph.** One new extended search and a re-read of the main papers found no prior proof of Ω(log n/ε). arXiv:2508.02182 looks in plain-text extraction as if it states Ω(log n/(φε)). On the rendered page it is φ^-1·√(ε^-1·log n).
- **√(aΔ) spectral bound.** One search found no prior arboricity-based bound.

This is a search result, not proof of absence. The honest description remains a short, clean observation (the analogue of the k-core argument in 2402.18020, Thm 6) plus a simple mechanism, and the document now says so.

## 5. Fix list

1. R2-1: relabel 2508.02182's √n algorithm as exponential-time (3 places).
2. R2-2: replace Ω̃(√n/ε) (2 places).
3. R2-3: replace the intermediate-δ upper bound with O(log n/ε) (2 places).
4. R2-4: correct Section 7, the docstring and `REVISION_NOTES.md`, and add the geometric-phase and Stage-1 tests.
5. R2-5 and R2-6: small edits.
6. Optional: improve the Theorem 3.2 constant to 2+3√2.

---

*Reproduction.* `verify.py` exits 0 in 4.8 s. The independent scripts are `r2.py` (Sections 2.1–2.3, R2-2, R2-4, R2-6), `spec.py` (Section 2.4) and `mut2.py` (mutations), in
`/tmp/claude-1000/-home-mfine--t3-scratch-2026-12-16-act-as-the-review-sub-a6c43d33/45303568-ac0c-4ce9-9349-fff545ab710a/scratchpad/`. That folder is under `/tmp` and may be cleared.
