# Round-2 referee report: Open Problem #21 (sparse PCA, computational–statistical privacy tradeoffs)

Reviewed on 2026-12-15: `SOLUTION.md` (md5 `1b99c399…`), `verify.py` (md5 `2f4229be…`), `REVISION_NOTES.md`, against `REFEREE_FABLE.md`.

## Verdict: MINOR REVISION

**The mathematics I was asked to re-check is correct.** The repaired (ε,δ) score attack, the tournament proof and the new proof of Corollary 2.2 all hold. I re-derived each one line by line and found no gap that affects a stated rate.

Four corrections are still needed before release. All are text edits, and none needs a new proof or another referee round.

| # | Required correction | Where |
|---|---|---|
| R1 | The [Kum+26] entry has a title that does not exist; the [CXZ24] title is also wrong | References |
| R2 | [CXZ24] is not worst-case DP, but Table 1 lists it as an ordinary (ε,δ)-DP baseline | Table 1, Section 1, Cor 2.2 |
| R3 | One parenthetical in Theorem 3(a) is false when ε ≪ δ | Theorem 3(a), second bullet |
| R4 | The claimed GSPPM crossover "near s ≈ 128–512" is contradicted by the paper's own table | Section 6, Audit 4 |

R3 was already in the Round-1 text and I missed it then.

## Round-1 items

| Item | Status | Check |
|---|---|---|
| **M1** truncation, missing tail, θ > 1, α range, risk notion | **Resolved** | Re-derived; see below |
| **M2** Corollary 2.2 | **Resolved** | New proof is correct; [LKJO22] authors and limits now right |
| **M3** open window | **Resolved** | 1/s ≪ ε/θ ≪ 1 and both branches of the gap formula re-derived |
| **M4** prior work | **Mostly resolved** | KPST26 Theorems 3, 6 and 7 match the source; R1 and R2 remain |
| **m1** log(e/θ) | **Resolved** | No `log(1/θ)` left anywhere |
| **m2** detection row, pure-DP scope | **Resolved** | |
| **m3** failure bookkeeping | **Resolved** | 3β/20 + 2(T+1)β/(5(T+2)) < 0.55β |
| **m4** constants | **Resolved** | 8B_t k_t and θ/(2√(1+θ)) both right |
| **m5** tournament proof | **Resolved** | See below |
| **m6** four error terms, s = 1 | **Resolved** | 0.4θ < 0.5θ; s = 1 handled separately |
| **m7** wording | **Resolved** | Threshold claims are qualified |

## Audit of the new proofs

### Theorem 3(a), (ε,δ) score attack: holds

- **Prior and Stein step.** I(π₁) = π²/γ², and the correction term is exactly 2α · (s−1)/(8α) = (s−1)/4. The bound ¾(s−1) is right.
- **Reduction to û.** ‖û − u‖ ≤ 2 sin∠ is true but stated without proof. If ⟨v̂,v⟩ ≥ 0, then ‖û − u‖ ≤ ‖v̂ − v‖ ≤ √2 sin∠. If ⟨v̂,v⟩ < 0, then v̂₁ ≥ 0 and v₁ ≥ √3/2 force sin∠ ≥ √3/2, while ‖û − u‖ ≤ 1. The largest ratio I found over 400,000 random cases was 1.15.
- **DP inequality.** Both tail directions integrate to the stated four-term bound, including 2δT.
- **Truncation.** With T = 2√2·θ/√(1+θ)·log(1/δ), the tail exponent is exactly 2 log(1/δ), so Pr[|A′_i| > T] ≤ δ². No α is hidden in T.
- **Second moment.** w lies in V_⊥ and V_⊥ ⊥ v, so the two Gaussian factors are independent. E[A_i²] ≤ 2θ²(s−1)/(1+θ) holds for every θ > 0.
- **Tail of A_i.** e^ε δ² + 2δ ≤ 5δ, giving the √10 constant.
- **Hypothesis on δ.** The three conditions used at the end follow from it. With c₀ = 1/16, the worst ratio on a grid of s, ε and α was 0.22, where at most 1 is needed.
- **Range of α.** α ≤ 1/(16π) gives ‖u‖ ≤ 8πα ≤ 1/2, as needed.

The pure-DP packing argument is also fine. The extension to small δ is not (R3).

### Theorem 3(b), estimation by tournament: holds

- **Statistic.** The identity Z = ⟨a,X⟩⟨b,X⟩, its expectation and the net size all check.
- **Privacy.** Clipping gives sensitivity 2B/n for every pair. A minimum over a fixed, data-independent set keeps it.
- **Bias and variance.** The bias is exactly θα/32 for the stated B, and the variance is at most 3(1+θ)² ≤ 12.
- **Separation.** I get S(u*) ≥ θα/16 and S(u) ≤ −3θα/8 for every bad u, matching the paper. The gap is 7θα/16 and the Exponential Mechanism loses at most θα/4.
- **Independent check.** On a true α/8-net (d = 3, s = 2, 162 points, 300 random v), the population scores were at least 0.177θα for u* and at most −0.552θα for bad u. The proof needs 0.125 and −0.4375.

### Corollary 2.2: holds, uniformly over θ ∈ (0, 1]

- **Initialization.** The two failure probabilities are below β₀/12 and β₀/16, within the claimed β₀/6.
- **Privacy.** Sensitivity is 2R_row·B_sc/m and each round is ε²/(8 log(1/δ))-zCDP. This converts to at most 0.89ε. Batches are disjoint and fixed in advance, so parallel composition applies across all four parts.
- **Error along v against total error.** This is the step that keeps the cost linear in d. The error along v must be at most θγ_min/8 ≈ θ/√d, which needs m ≳ d/θ² + d/(θε). The total norm needs the same order. Both are argued correctly.
- **Growth.** The map (7γ/8)/(γ + 1/4) gives a factor of at least 3/2 below 1/3 and at least 1/2 from there on. R rounds suffice for d from 2 to 10⁹.
- **Selection.** γ*² ≥ 1/4 − 1/8 = 1/8, so γ* ≥ 1/(2√2). It costs only Õ(1/θ² + 1/(θε)), and a useless candidate does no harm.

**Independent simulation**, written from scratch with the stated constants and the 4-way split (n is the total):
- *Privacy-dominated (ε = 0.5):* n\*θε/d stayed between 21,000 and 28,000 for d from 250 to 4,000 and θ ∈ {1, 0.1, 0.02}.
- *No noise:* n\*θ²/d stayed between 111 and 145 for the same d and θ ∈ {1, 0.3, 0.1}. This is the d/θ² term, which `verify.py` does not exercise.
- *Warm start, selection and refinement together*, with the sparse candidate deliberately useless (d = 4,000, s = 200, θ = 0.2, ε = 0.5): the dense candidate was selected 20/20 times and sin∠ ≤ 0.014 at n = 3·10⁹. At n = 3·10⁸ it fails, so the constants are large.

## Required corrections

### R1. Two bibliography entries are wrong

- **[Kum+26], arXiv 2603.02607.** The paper is "Combinatorial Sparse PCA Beyond the Spiked Identity Model" by Kumar, Sarkar, Tian and Zhang. The listed title, "Analysis of Truncated Power Iteration from Coordinate Initializations", is not its title. It appears to have been built from my Round-1 description.
- **[CXZ24], arXiv 2401.03820.** The title is "Optimal Differentially Private PCA and Estimation for Spiked Covariance Matrices".

I checked titles and authors against arXiv only for these two, [KPST26], [CWZ23] and [LKJO22]; the last three are correct. Check the remaining entries the same way.

### R2. [CXZ24] does not give worst-case DP

Table 1 uses [CXZ24] as the (ε,δ)-DP baseline Õ(d/(θ²α²) + d/(θαε)) in two rows. That paper defines a neighbouring dataset by replacing a record with an **i.i.d. copy**. Its algorithm is (ε,δ)-DP only **with high probability over the data** (Lemma 2 and Remark 1, which says worst-case privacy is not pursued). This submission requires DP on all datasets, so the two are not comparable without a caveat.

Add the caveat in Table 1, in Section 1 and beside the Cor 2.2 comparison with "dense DP-PCA".

This helps the paper. As written, a reader can object that Cor 2.2's warm start already follows from [CXZ24] at constant α. It does not, because the privacy notion is weaker, and the paper should say so.

### R3. The small-δ clause in Theorem 3(a) is false as stated

The second bullet claims the s·log(ed/s) privacy bound for "(ε,δ)-DP with δ ≤ e^{−Ω(s log(ed/s))}".

**Counterexample.** Release each record independently with probability δ, then run a non-private estimator on the released records. This is (0,δ)-DP and needs only n ≈ (1+θ)s·log(ed/s)/(θ²α²δ). Fix δ and let ε → 0: the claimed lower bound √(1+θ)·s·log(ed/s)/(θαε) exceeds this without limit.

**Fix.** Require **δ ≤ ε·e^{−C s log(ed/s)}**. Group privacy at distance k then costs an additive term of at most δ/(e^ε − 1) ≤ δ/ε, which the packing argument absorbs when kε ≲ s·log(ed/s). Alternatively, delete the parenthetical. The pure-DP claim and the first bullet are unaffected.

### R4. The stated crossover is not supported

Audit 4 says the crossover occurs "near s ≈ 128–512 depending on vector shape". In the paper's own table (d = 10⁵, s ≤ 256), GSPPM catches the baseline in only one of four cases, (ε,δ)-DP with the power-law vector. At s = 256 it still needs 1.5 times as many samples for flat v under (ε,δ)-DP, 2.1 times for flat v under pure DP, and 1.7 times for power-law v under pure DP.

I extended the same comparison to larger s. Entries are GSPPM samples divided by baseline samples:

| s | flat, (ε,δ) | flat, pure | power-law, (ε,δ) | power-law, pure |
|---|---|---|---|---|
| 256 | 1.46 | 2.41 | 1.00 | 1.88 |
| 1,024 | 0.94 | 1.29 | 0.78 | 1.46 |
| 4,096 | 0.53 | 0.64 | 0.78 | 1.37 |
| 16,384 | 0.27 | 0.34 | 1.65 | 3.11 |

- For flat v, the crossover is near s ≈ 1,000 under (ε,δ)-DP and between 1,024 and 4,096 under pure DP. Both are beyond √d ≈ 316.
- For power-law v under pure DP, there was no crossover up to s = 16,384.
- The baseline here is support selection only, at correlation 0.75. That target favours it on power-law vectors, where a few large coordinates are enough.

The worst-case asymptotic claim is proved and stands. Replace the crossover sentence with these facts.

## Optional improvements

- **Constant β against expected risk.** Table 1 matches constant-β upper bounds to an expected-risk lower bound. One sentence closes this. Run the estimator on O(log(1/α)) disjoint batches and output an estimate within 2α of more than half the others. This is post-processing, so privacy is unchanged. It also boosts Cor 2.2 without the private selection step the paper mentions.
- **Cor 2.2 text.**
  - Define a_{w_r}.
  - Say that Final Refinement starts from γ ≥ 1/(2√2) rather than 1/2, which changes constants only.
  - The β₀/3 total is exact if initialization is charged 7β₀/48. With the rounded β₀/6 and both per-round events charged separately, it comes to 0.354β₀. The final 1 − β₀ is unaffected.
- **Window in Table 1.** Add "at constant α", as Frontier A does. For small α the refinement terms shrink the window.
- **Theorem 3(a).** Cite a source for the classical non-private minimax bound, and include the two-line proof of ‖û − u‖ ≤ 2 sin∠.
- **Section 6 opening.** "Every step … underwent … an independent referee audit" overstates it. Both rounds excluded the sparse-mean, heavy-tailed and regression rows of Table 1.

## `verify.py`

It runs and exits 0 (82 s here), and every figure I compared with the Section 7 table reproduces. Tests 1c, 2c and 2d now follow the stated algorithms much more closely. Section 7 still says that "all algorithmic and analytical claims" were verified. Soften this, because:

- **3f** uses a 120-point net with resolution about 0.195, while the theorem requires α/8 ≈ 0.031. It makes one draw, so it illustrates the mechanism but does not test the theorem's hypotheses.
- **2e** covers the warm start only, and only where privacy noise dominates. Selection, refinement and the d/θ² term are untested. My runs above cover them.
- **3e** plugs in the analytic bound δ² for the new T. It confirms the arithmetic, not the tail bound itself.
- **4a–c** evaluate the paper's own formulas for U and L.
- **1c** uses a first-order solver without a certificate that its error is below B/(10n).

## Scope

- **Re-derived this round:** Theorem 3(a), Theorem 3(b) estimation and Corollary 2.2 in full; the changed parts of Theorems 1 and 2 and Corollary 2.1; the open window.
- **Checked against source text:** KPST26 Theorems 3, 6 and 7, and CXZ24's upper bound and privacy definition.
- **Not audited:** Table 1 rows on sparse mean, heavy-tailed mean, regression and k-RCS; the remaining bibliography; novelty beyond Round 1.

## Conditions for acceptance

Make corrections R1–R4. If they are made as described, I recommend **ACCEPT** without another round.
