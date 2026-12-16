# Round-2 Referee Report: Batch-2 DP Open Problem #25 (Private Distribution Testing)

- **Audited:** `SOLUTION.md` (sha256 `c29fa2ef…`), `verify.py` (`03187fa8…`), `REVISION_NOTES.md` (`38e332eb…`), against `REFEREE_FABLE.md` (`89a0e2a8…`). None was modified.
- **Date:** 2026-12-16

## 1. Verdict: **MINOR REVISION**

All five Round-1 P0s and all seven P1s are resolved in substance. I re-derived every repaired proof and found no false theorem and no broken algorithm.

Acceptance is held back by a short list of local errors, mostly in text or tests added by the revision (§3). Each has a fix of one to three sentences, and none changes a rate. The two that matter most:

1. **The Type-I proof for Algorithm 4's vote contains a false inequality.** It claims c_h/15 + c_h/16 < c_h/8, but the left side is 0.129·c_h. As written, the proof gives Type-I ≤ 0.344, not ≤ 1/3.
2. **`verify.py` passes only for favourable seeds.** With its seeds shifted, 10 of 24 runs fail. It also never applies Test B's decision rule to data.

No further full review is needed. A check of the §3 edits is enough.

## 2. Status of the Round-1 findings

### P0

| # | Item | Status | Basis |
|---|---|---|---|
| P0-1 | Credit Zhang `2108.05000` Thm 7 | **Resolved** (one new misstatement, N3) | Checked against the thesis PDF: Theorem 7, the S₁ statistic and Lemma 15 are as credited. The title, summary, table row, §2 and §4 now present Theorem 1 as a known warm-up |
| P0-2 | Algorithm 4 joint pan-privacy | **Resolved** | The density of (S_τ, Ĥ) factors exactly, and one factor cancels in each case. Correct for every τ |
| P0-3 | Test A threshold, Algorithms 2 and 3 | **Resolved** | H₀ needs only √k/α² + k^{1/3}/(α^{4/3}ε^{2/3}) + 1/(αε) (1/α² is absorbed). Both H₁ cases give E[S₁] ≥ 2τ_A: 0.1125 and 0.0530 (Alg. 2), 0.1125 and 0.0466 (Alg. 3), against 2/45 = 0.0444 |
| P0-4 | Calibrated vote; k = 2 | **Resolved in design**; arithmetic slip N1 | Skipping the hash at B = k is correct. p₁ ≥ 0.628·c_h > c_h/2 is correct |
| P0-5 | Robust-shuffle lower bound, γ < 1/2 | **Resolved for uniformity and identity**; the closeness step needs a sentence (N4) | Dilution, dummy count, privacy on both sides of the intrusion and advantage 1/4 all check |

### P1

| # | Item | Status |
|---|---|---|
| P1-1 | Credit Cheu–Ullman Thm 3.1 | **Resolved.** The stated δ ≲ ε²α²/k² range follows from their condition with log\|V\| = Θ(k) |
| P1-2 | Theorem 2 variance, c₀ = 2048 | **Resolved.** The split gives 3/c₀ + 1/(16c₀) = 49/(16c₀) ≤ 4/c₀, then 32/c₀ = 1/64. The constant 1/324 in τ_B also checks (18·4·√5 = 160.997 < 162) |
| P1-3 | Theorem 3 variance, c₀ = 8192 | **Resolved**; one harmless slip, N2. I re-derived the coefficients 51, 39, 39 and 78. The cross term and the V_T level are handled correctly |
| P1-4 | Lemma D, γ ∈ (0,1] | **Resolved.** Both inequalities and the proof are correct; the drafting residue is gone |
| P1-5 | `verify.py` runs the literal algorithms | **Mostly resolved**; see N5 |
| P1-6 | Shuffle protocol specification | **Mostly resolved.** The all-cell dummies fix the dropout attack. Two utility details remain (N6) |
| P1-7 | "Optimal" β-dependence | **Resolved** |

### P2

All twelve items are addressed. I re-derived these:

- **P2-1:** the ½·m₂α partition is now exhaustive.
- **P2-2 and P2-10:** Lemma E holds in both β ranges, and the binomial mode bound holds.
- **P2-3:** the α-farness argument is correct.
- **P2-4:** the coupling is correct. Skipping Test B when m₂ ≥ k forces m₁ > m₂ ≥ 64, so the truncation error is below 0.001.
- **P2-9:** the δ ≤ c/n statement is no longer circular.

## 3. Findings to fix

### Required

**N1. False inequality in Theorem 5, H₀ step for 2 ≤ B < k.** The text claims p₀ ≤ c_h/15 + c_h/16 < c_h/8. In fact 1/15 + 1/16 = 0.1292 > 0.125, and the unrounded 5.1/80 + 1/16 = 0.12625 also exceeds it. With r = 24/c_h, Chebyshev then gives 0.12625/(0.12375² · 24) = **0.344 > 1/3**.
*Fix:* require 6e^{−m/6} ≤ c_h/32, which only changes the constant in "m ≥ C". Then p₀ ≤ 0.095·c_h. The other steps are unaffected.

**N2. Arithmetic slip in Theorem 3's recursion.** The three displayed inequalities sum to (234/c₀)μ², not (195/c₀)μ². The next line should then read about 239/8192, not 200/8192.
*Effect:* none downstream. The final coefficient is 154.5/8192, still below the stated 155/8192.

**N3. Zhang's Lemma 15 is mischaracterised.** §2 item 3, §4 and the notes say it bounds *add/remove* sensitivity by 2. The thesis defines sensitivity over Hamming distance ≤ 1, i.e. **replacement** (Definition 2), and its proof says "one of the symbols is changed in Y₁ⁿ. This would cause at most two of the Mᵢ to change, which changes Z by at most two."
*Fix:* say that Lemma 15 states Δ ≤ 2 under replacement, that the correct value is 4, and that this affects only constants. The present wording attributes a definition to Zhang that the thesis does not use.

**N4. Robust-shuffle lower bound for closeness (Theorem 5(2)).** "Simulate Q = U_k locally, so Theorem 4 directly yields" the bound is not enough. The closeness protocol has 2n users, so γ-robustness protects only honest sets of size ≥ 2γn. The induced n-user uniformity protocol is therefore only guaranteed 2γ-robust, which covers γ < 1/4, not γ < 1/2.
*Fix:* apply the pan-private reduction to the closeness protocol directly and use the Q-users as U_k dummies. At least n + 2⌈γn⌉ dummies are available. Placing 2γn before and 2γn after the stream needs 4γn ≤ n + 2γn, i.e. γ ≤ 1/2, so the claimed range is recovered for γ < 1/2. Also state whether "γ" refers to n or 2n users.

**N5. `verify.py` is seed-dependent and still overstates coverage.**
- **Seeds.** It exits 0 as shipped. Adding 1000·s to every seed, for s = 1,…,24, gives **14 passes and 10 failures**. Both causes are test design, not mathematics:
  - Six failures come from asserting Type-I ≤ 0.01 where the true rate is about 0.01 (C = 100, 2000 trials).
  - Four come from asserting a ratio ≤ 1.15·e^ε between hit counts that can be close to zero.
- **Test B is never decided on data.** I counted the calls. Suite 7 evaluates `stat_H_uneq` **0** times: its dense case skips Test B, and its "literal sparse" case draws Gaussians from computed moments. Suite 8 evaluates `stat_H_prod` 100 times, all for a comparison of means, without applying τ_B.
- **Votes.** Suites 9c and 9d use c_h = 1/8 and 1/4, not a proved constant.
- **Text mismatch.** §9 item 7 says the Theorem 2 null error drops "to 0.000"; the script prints 0.009 and 0.010.

*Fix:* use C ≥ 300 in 7a; compare ratios only when both counts are large; run Test B with its literal rule (the bin-type method in §4 does this exactly at k = 10¹²); correct the labels.

**N6. Shuffle upper bound, utility paragraph.**
- **Factor 2.** All 2n users add Poi(μ/(γn)) to every cell, so each cell receives Poi(2μ/γ), not Poi(μ/γ). The analyzer must subtract 4μ/γ, not 2μ/γ. Only constants change.
- **Missing de-Poissonization.** Private-coin assignment of a fixed n users gives *multinomial* counts, but the analysis being reused needs independent Poisson cells.
  *Fix:* let each user send its real message only with a small constant probability q. The number of participants is then within TV distance q of Poi(nq), which makes the cells independent Poissons up to error q per side.

**N7. The ε > 1 remark is wrong by a factor 2 in the exponent.** DLap(e^{−ε/2}) has variance 2e^{−ε/2}/(1−e^{−ε/2})² = Θ(**e^{−ε/2}**), not Θ(e^{−ε}). At ε = 16 it is 6.7·10⁻⁴, against e^{−16} = 1.1·10⁻⁷. The mechanism described therefore gives k^{2/3}/(α^{4/3}e^{ε/6}) and k^{1/2}/(αe^{ε/4}). The denominator shift C₀/ε² must also be rescaled. Round 1 did not flag this. It lies outside the theorems.
*Fix:* correct the exponents or delete the remark.

### Optional

**N8. Lemma numbers (checked in the current arXiv PDFs).**
- "BCJM20, Lemma 3.6" for the Poisson mechanism is wrong; that lemma is an elementary inequality in γ. Cite the privacy proof of Theorem 4.2, with Lemma 2.4 (binomial mechanism).
- The AJM20 result with probability 1/954 is **Lemma 4** (restated as Lemma 10), not Lemma 5, and it covers only distance from uniform.
- For general P, Q, cite Canonne–Sun Lemma 2.11 (domain compression of ACHST20). It uses a uniformly random partition, so either use that in Algorithm 4 or note the equivalence.

**N9. Practical constants.** Test B needs a large constant, because τ_B is far below the true H₁ mean. I measured Type-I ≈ 0.47 at C = 100 and ≈ 0.01 at C = 3000. This is consistent with the theorem, since it does not depend on k (§4), but one sentence would help readers.

## 4. Independent checks

Scripts are in `/tmp/p25_r2/` (NumPy/SciPy, not derived from `verify.py`).

| Check | Result |
|---|---|
| `python3 verify.py` as shipped | exit 0, all 10 suites, 7.4 s |
| Same with 24 shifted seed sets | **14 pass, 10 fail** (N5) |
| Last-element attack at τ = n−1, old one-sided noise | δ(ε=1) ≥ 0.102 |
| Same attack, repaired Algorithm 4 | δ(ε=1) estimate 3·10⁻⁷, consistent with Monte Carlo error around the proved value 0; largest ratio 1.98 < e |
| Algorithm 4 at k = 2, ε ∈ {1, 0.1, 0.01}, m = 100·(1/α² + 1/(αε)) | Type-I 0.000, power ≥ 0.9999 |
| 2-sparse k = 1000, ε = 0.001, **literal c_h = 1/954** (r = 22,896), m = 10⁷–10⁹, 100 trials | Type-I 0.000, power 1.000 |
| Denominator moment E[(v/D)²], ε ∈ {1, 0.3, 0.05} | ≤ 0.996 (claimed ≤ 5.1) |
| Lemma D, wide grid with γ ∈ [10⁻⁵, 1] | LHS/middle ≤ 0.090; middle/RHS ≤ 1 |
| Theorem 2 variance split at c₀ = 2048 | a ≤ r part ≤ 0.011 of its bound; a > r part ≤ 0.49; total variance ≤ 0.002 of the (1/64)(E Z)² bound |
| Theorem 3 recursion on four small tables (c₀ = 8192 and 64) | the bounds for Var(H), V_H and V_T (V_K not tested) hold with a factor ≥ 17 to spare |
| Lemma E, s ≤ 5000; binomial mode bound, n ≤ 10⁴ | ratios 0.707, 0.088 and 0.993, all ≤ 1 |
| Shuffle reduction, 499 values of γ in (0, 1/2) | Pr[M > m] ≤ 7.4·10⁻⁸ (needed ≤ 1/12); m ≥ 1.9·θn |

**Algorithm 2 with Test A, Test B and all literal constants.** Light bins are i.i.d., so I sampled exact counts of bin types instead of simulating bins. Test A is Poissonized. α = 1/4, ε = 1, n₁ = 2k, and C multiplies the full n₂ bound. Entries are total Type-I error:

| Null instance | C=100 | C=300 | C=1000 | C=3000 | C=10000 |
|---|---|---|---|---|---|
| uniform, k=10¹² | 0.471 | 0.407 | 0.225 | 0.010 | 0.000 |
| uniform, k=10¹⁶ | 0.469 | 0.405 | 0.219 | 0.013 | 0.000 |
| half the mass on 50 bins, k=10¹² | 0.439 | 0.320 | 0.061 | 0.000 | 0.000 |
| half the mass on 50 bins, k=10¹⁶ | 0.438 | 0.320 | 0.064 | 0.000 | 0.000 |

Power was 1.000 in every cell. The error falls with C **at the same rate for every k**, so a universal constant exists. This is the property that failed in Round 1. Test A alone contributes ≤ 0.010 at C = 100 and 0.000 from C = 300 on.

**Algorithm 3, Test B regime.** I ran Test B with literal c₀, noise and τ_B on K × K tables with n = 0.9K², α = 1/4 and ε = 1. In the skewed case a quarter of each marginal sits on 4 symbols. Here C is n divided by the theorem's bound. Trial counts are small, so this is a sanity check, not a precise error estimate. Test A was not rerun here; suite 8a covers its null behaviour.

| Table | C | H₀ trials | τ_B/SD | Type-I | Power (trials) |
|---|---|---|---|---|---|
| K=2,000, skewed | 68 | 40 | 0.22 | 0.475 | 1.00 (10) |
| K=8,000, skewed | 270 | 60 | 1.2 | 0.083 | 1.00 (15) |
| K=20,000, uniform | 680 | 12 | 2.4 | 0/12 | 3/3 |
| K=20,000, skewed | 680 | 12 | 3.9 | 0/12 | 3/3 |
| K=30,000, skewed | 1,030 | 8 | 3.7 | 0/8 | not run to completion |

The error vanishes as C grows, and the H₁ standard deviation is below 1% of the mean at every size, as the variance recursion predicts.

## 5. Novelty and positioning

The repositioning is accurate. Zhang, Cheu–Ullman Theorems 2.6 and 3.1, BCJM Lemma 4.9 and Canonne–Sun Corollary 1.4 are credited for what they prove, and I confirmed those statements in the PDFs. The Canonne–Sun quotations ("much trickier than expected", "vacuous") are genuine. I did not repeat the Round-1 novelty search, so its caveat stands: not finding prior work does not prove novelty.

The contributions I consider correct and apparently new are:

- unequal-sample closeness (Theorem 2);
- independence testing (Theorem 3);
- the approximate pan-private k^{2/3} lower bound for δ ≤ c/n (Theorem 4);
- the log-free pan-private closeness tester (Algorithm 4);
- the robust-shuffle lower bounds for γ < 1/2 (for closeness, once N4 is added).

## 6. Checklist for acceptance

1. N1: tighten the coupling error to c_h/32.
2. N2: replace 195 by 234 and 200 by 239.
3. N3: correct the description of Zhang's Lemma 15 (§2, §4, notes).
4. N4: add the 2n-user reduction for closeness.
5. N5: make `verify.py` robust to seeds, run Test B's literal rule, and fix the labels.
6. N6: fix the factor 2 and add the subsampling step.
7. N7: correct or delete the ε > 1 remark.
