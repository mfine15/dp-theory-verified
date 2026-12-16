# Round-2 referee report: Batch-2 DP Open Problem #24

**Reviewer:** `claude-fable-5-2`. **Date:** 2026-12-16.

Audited files. I did not modify them, and their hashes are identical before and after the audit. Line numbers refer to these versions.

| File | SHA-256 |
|---|---|
| `SOLUTION.md` | `76fad23630d66f522a721933a99ed60196067bfd4f4685e613f05a6a613aa985` |
| `verify.py` | `a55dfb7de6eb86c7d922ceb8dc9eb2486216cb62025c76a352a85d85985128ac` |
| `REFEREE_FABLE.md` | `c1d4799c1cd5e75cbf7fc0ae5df0cbe05e548355c426245f82cb8aed4604b666` |
| `REVISION_NOTES.md` | `554fe8e4e499ad089fdd1ac9b3d20faf556b12d0ce14e6a70cbd738734960c91` |

## 1. Verdict: MINOR REVISION

**Open items: 0 P0, 4 P1, 7 P2.**

The main results now hold. I re-derived the repaired chain by hand: the rescaled `B`, the shifted Loewner bounds, the `p_in` derivative argument, the sensitivity constants, the solver certificates and the accuracy arithmetic. I found no error that breaks Theorem 1's privacy, accuracy or sample bound, or any part of Theorem 2. My attacks found no counterexample to any of them.

It is not yet an ACCEPT, for four reasons:

1. The privacy proofs of both theorems use a case split that leaves one case unproved (R2-P1-1). The claim is true, and redrawing the split fixes it.
2. Theorem 1's stated Stage 2 runtime omits the `O(m₂d²)` whitening cost (R2-P1-2).
3. Corollary 2.1's formula for `m₀` is wrong for large `ε` (R2-P1-3).
4. Two arXiv IDs added in the revision point to unrelated papers, and two literature rows misstate prior work (R2-P1-4).

None of these needs a new idea. I do not need to see another full round if the fixes below are applied as written.

## 2. Round-1 findings, point by point

| Round-1 item | Status | Evidence |
|---|---|---|
| **P0-1** radius `B` | **Resolved** | `B > 16√2·C√d` (Alg. 1) and `B > 16√d` (Alg. 2). Rademacher inputs give `p_in = 1` in every case I ran. |
| **P0-2** `n_sm`, `F_B` bounds | **Resolved** | Both matrix inequalities, both shifted bounds and `n̂_sm ≤ 0.575 U_N` re-derived for all `k > 2`. |
| **P0-3** missing sample terms | **Resolved** | Every PTR and noise condition now follows from the stated `n` in both theorems. |
| **P0-4** hypercontractivity, HPTR | **Resolved** | No "no hypercontractivity" phrase remains. HPTR's Definition 3.14, `k ≥ 3`, Corollary 3.16 and `δ = e^{-Θ(d)}` match the paper. |
| **P0-5** `verify.py` | **Resolved**, with residue R2-P2-6 | Parameters match the paper. Outliers up to `10³⁰⁰` no longer cause aborts. |
| **P1-1** `p_in` sensitivity | **Resolved** | The path-derivative proof of Lemma 3.4(3) is correct. |
| **P1-2** halting rules, proviso | **Resolved**, but see R2-P1-1 | Step 0 is data-independent. The proviso value `< 0.0026` is right. |
| **P1-3** certificates, rates | **Resolved**, but see R2-P1-2, R2-P2-5 | Both certificates and both iteration bounds are correct. |
| **P1-4** Corollary 2.1 | **Partly resolved** | The trace condition and union bound are correct. `m₀` is still wrong for large `ε` (R2-P1-3). |
| **P1-5** accuracy constants | **Resolved** | `√2.01·α/2 = 0.709α`, and `3/8 + 1/2 = 7/8`. |
| **P1-6** Proposition 3A | **Resolved**, with residue R2-P2-4 | The collapse at `p = 1/(2R²)` is correct in population, and so is the new `k > 2` lower bound. |
| **P1-7** literature | **Partly resolved** | Ramsay, AUZ, Narayanan and KDH are now right. KMV and HKMN are not (R2-P1-4). |
| **P2-1 to P2-8** | **All 8 resolved** | Uniqueness notes, decoupled `κ`, `k ↓ 2` remark, terminology, tone, Lemma 3.5 sum (0.6275) and relative link all checked. |

**Tally:** P0 5/5 resolved, P1 5/7 fully resolved and 2/7 partly, P2 8/8 resolved. There are two regressions: the wrong arXiv IDs, and the Stage 2 runtime claim. My own Round-1 report contributed to the second by suggesting `Õ(nd^{1.5})` without the whitening cost.

## 3. Remaining P1 findings

### R2-P1-1. The privacy case split leaves a gap in both theorems
**Where:** lines 173 and 204 (Lemma 3.3(2)), 323 and 353 (Theorem 1), 440 (Theorem 2).

The proofs split on whether the two scores are **both positive**. The sensitivity bounds are proved only when one score **exceeds 1**.

- **Stage 2 and Algorithm 2.** When both scores lie in `(0, 1]`, the text calls `|ΔΓ̂₂| ≤ 1` trivial, which is right. Subcase B2 then uses `‖μ̂₀(D) − μ̂₀(D′)‖ ≤ Δ_μ`, which was derived only under `Γ̂₂(D) > 1`. Theorem 2 has the same gap.
- **Stage 1.** Line 204 claims `d_R(Ŝ, Ŝ′) < η + 2ν₁` whenever both scores are positive. Its proof needs `ψ₁ > ¼` at an exact minimiser. A certified `ψ̂₁` just above ¼ allows `ψ₁` to be as low as `¼ − 0.106η`, where Lemma 3.3(1) does not apply as stated.

**Fix:** split on `max ≤ 1` versus `max > 1`.
- If `max ≤ 1`, each dataset passes the test with probability below `δ_i/2`, and nothing about later stages is needed.
- If `max > 1`, all the proved bounds apply, and the neighbour's score is automatically positive.

Use this split for `Γ̂₁`, for `Γ̂₂`, and for `Γ̂` in Algorithm 2. Restrict the `d_R` claim in Lemma 3.3(2) to `max > 1`. The algorithms and constants do not change.

### R2-P1-2. Theorem 1's Stage 2 runtime omits whitening
**Where:** lines 55 and 416.

The text claims `O(m₂d(√d + log m₂)) = Õ(nd^{1.5})`. That covers only the gradient steps. Algorithm 1 must also compute `Ŝ^{-1/2}X_i` for every `i` and form the two `d × d` matrices behind `q̂₀` and `n̂_sm`. Each costs `O(m₂d²)` with standard arithmetic, which is the accounting the document uses for Stage 1.

**Fix:** state `O(m₂d² + m₂d log m₂ + d³)`. Alternatively, invoke fast matrix multiplication explicitly: `O(m₂d^{ω−1})` with `ω < 2.5` does fit inside `Õ(m₂d^{1.5})`. Theorem 2 needs no whitening, so its `Õ(nd^{1.5})` claim is correct.

### R2-P1-3. Corollary 2.1: `m₀` is wrong for large `ε`, plus two smaller slips
**Where:** lines 70 and 449–451.

- **Missing additive term.** The proof needs `m₀γ/(12L₀) > τ₀ ≥ 1` and a Chernoff bound, so `m₀ ≳ (L₀/γ)·log(1/β)` for every `ε`. The stated `m₀` tends to 0 as `ε` grows. With `L₀ = 2, γ = ½, δβ = 10⁻⁷, ε = 100` the expression inside `Θ(·)` is 0.52, while the proof needs at least 48. Its logarithm also becomes negative. Use `m₀ = Θ((L₀/γ)[log(1/β) + (log(1/(δβ)) + log(1 + L₀/(γε)))/ε])`. The total sample complexity is unaffected up to `c, γ` factors.
- **Off by one.** An interval of ratio `2/(c√γ)` can meet `⌈log₂(2/(c√γ))⌉ + 1` dyadic bins. For example, `[1.5, 3]` meets two bins, not one. Add 1 to `L₀`.
- **Scale may be too small.** The proof gives only `σ̂ ≥ cσ`, so Theorem 2's hypothesis can fail at scale `σ̂`. Run Algorithm 2 with scale `σ̂/c`.

### R2-P1-4. Citations and literature rows
I checked every arXiv ID against the arXiv API and read the relevant passages of KMV, HKMN, HPTR, KDH and Anderson et al.

| Where | Problem | Correction |
|---|---|---|
| Line 414, `2002.07880` (cited as Franks–Moitra) | This ID is a paper on speeches of US presidents. | `arXiv:2002.00071` |
| Line 414, `1906.05962` (cited as Bürgisser et al.) | This ID is a paper on audio-visual speech recognition. | `arXiv:1910.12375` |
| Line 18, KMV `2112.03548` | Listed as "Pure / (ε,δ)" with `Σ` "Known / certifiable". | Theorem 1.2 is **(ε,δ)-DP only**, with **unknown `Σ`**, Mahalanobis error and polynomial time. It assumes `Σ ⪰ 2^{-poly(d)}I`, which the authors call a numerical artifact. |
| Line 19, HKMN `2212.05015` | Credited with an efficient SoS result for even `k ≥ 4` moments. | The paper proves an efficient result for bounded **covariance**, and says only that it **expects** to extend to other bounded-moment assumptions. The general-`k` statement after Lemma 2.1 is inefficient, as the table says. |

The KMV error matters most. KMV is an earlier polynomial-time, unknown-covariance, Mahalanobis estimator, so line 33 should discuss it next to Kuditipudi–Duchi–Haque. The novelty claim survives: KMV needs SoS-certifiable subgaussianity and about `d^{4k}` samples.

## 4. Remaining P2 findings

1. **False Loewner sandwich (line 343).** `e^{-2η}Q₀(ũ) ⪯ Q₀(u′) ⪯ e^{2η}Q₀(ũ)` fails, because conjugation rotates eigenvectors. With `ũ = e₁` and an off-diagonal `H` at `η = 1/200`, the upper gap has an eigenvalue of `−3.0·10⁻⁴`. Only `λ_max` is used, and the same sandwich is true for `λ_max`. State it that way.
2. **Failure-probability sum (line 405).** Four events have probability `β/16`, not three: gradient concentration, Hoeffding, `G̃₀` and `F̃_B`. The total is exactly `β`, not `15β/16`. The theorem still holds.
3. **Spike size (line 467).** Opposite-sign spikes give `Z² ≈ 2/p = 4R²`, not `2R²`. Nothing depends on it.
4. **"Sharp pairwise threshold" (lines 469, 490; `verify.py` output).** This is true for `S*₁₁` but false for `Γ₁`. At `R² = 80` the population fixed point gives:

   | `p·R²` | 0.25 | 0.40 | 0.50 | 0.52 | 0.65 | 0.72 | 0.75 | 1.0 |
   |---|---|---|---|---|---|---|---|---|
   | `S*₁₁` | 2·10⁻¹⁰ | 5·10⁻¹⁰ | 2·10⁻⁸ | 0.995 | 0.994 | 0.994 | 0.994 | 0.994 |
   | `ψ₁` | 0.501 | 0.203 | 0.005 | 0.000 | 0.000 | 0.205 | 0.316 | 0.981 |

   So `Γ₁ = 0` on roughly `0.375 ≤ pR² ≤ 0.73`. The choice `p = 1/(2R²)` also sits exactly on the jump of `S*₁₁`. That is why `verify.py` prints `S*₁₁ = 0.335` in a test meant to show `S*₁₁ → 0`; there `ψ₁ = 0` comes from spikes beyond `¾R²`, a different mechanism. Use `p = 0.45/R²` to show both effects robustly.
5. **Scope of "affine-equivariant" and "polynomial-time" (lines 50, 55).**
   - The coordinate-wise median is not rotation-equivariant, and `Ŝ^{-1/2}` is equivariant only up to a rotation. Exact equivariance holds for the ideal minimiser. The finite algorithm is equivariant up to `B/(100m₂)`.
   - The finite-time claim uses real arithmetic with matrix exponentials and exact Laplace and Gaussian sampling. Say "real-RAM operations", not a word-RAM bound.
   - Rounding each record to a public bit-length `L` first would extend the finite-time privacy claim to all datasets.
6. **`verify.py` implementation.** This affects the script, not the theorems.
   - *A one-record release gap remains.* The rank tests at lines 186 and 195 depend on the data. I ran the literal `d = 2, k = 20, C = 1.30` setup with the second axis scaled by `s`, and replaced one record. At `s = 10⁻³⁰`, release is **0/3 on `D` and 3/3 on `D′`**. At `s = 10⁻¹⁸, 10⁻²⁰, 10⁻²²`, single runs also abort on `D` and release on `D′`. At `s ≥ 10⁻¹⁶` both release. Exact arithmetic would release on both. Document the supported conditioning range and soften "immune".
   - *The certificate is for the wrong iterate.* Lines 234–235 compute the gradient at `S` and then return the next iterate. In my check the returned matrix also met the tolerance, but it should be certified itself.
   - *The gradient-descent fallback* described at line 415 is not implemented.
7. **Notation (Lemma 3.3(1)).** The second-derivative formula needs `H` replaced by a rotated `K` with the same norm, unless `H` commutes with `A₀`. The bound is unchanged.

## 5. Derivations re-checked

| Claim | Result |
|---|---|
| `F_B ⪯ 4·1uuᵀ`, `F_B² ⪯ 4B²·1uuᵀ` | Correct and sharp, attained at `‖u‖ = B/2`. |
| `B²/U_N = 16(4√2)^{2/(k−1)}C^{k/(k−1)}d/α^{k/(k−1)}`, `U_N/B ≤ √2·α/√d` | Correct. |
| `q̂₀ < 3.5` | `1.25·2.4 + 5/16 = 3.31`. The Bernstein deviation is 0.375, against 0.39 allowed. |
| `n̂_sm ≤ 0.575 U_N` | `8.04/32 = 0.251`, deviation 0.101, shift term 0.012. The `8^{k−2}` factor is gone. |
| Bias `≤ α/60`, `α/64`; tail `< 1/8`, `< 1/9` | Correct, including `k = 2` in Theorem 2. |
| `\|ṗ_in\| ≤ (2 − p)‖H‖` | Correct. The bootstrap on `p_in ≥ 0.48` closes. |
| `s₂ₐ, s₂b, s₂c, Δ_μ` with solver error | All budgets close: `33.08 < 34`, `8.27 < 9`, `65.16 < 66`, `71.03 U_N + 88 ≤ 0.95(75U_N + 120)`. |
| Stage 1 certificate and rate | Correct: strong convexity `0.22 > 0.2`, smoothness `R²`, and the `O(d³L)` potential gap. |
| Stage 2 rate | Correct: a drop of `3B/32` per step outside the ball, then a factor `5/8` on `r²`. |
| Proposition 3A(2) | Correct: `p = (C/2)^{−2k/(k−2)}`, with Minkowski across coordinates. |

## 6. Tests I ran

| Test | Outcome |
|---|---|
| Authors' `verify.py` | All 8 suites pass, exit 0, 5m23s. Printed numbers match §8. |
| Literal Algorithm 1, Rademacher, full runs at `n = 8·10⁶`, `ε = 8` | `(k,α) = (8, 0.1)` and `(6, 0.2)`: 3/3 released each, maximum error 0.0048. |
| Stage 2 statistics, Rademacher, `k ∈ {4.5, 5, 6, 8, 20}` | `p̂_in = 1`, `q̂₀ = 1`, `n̂_sm = 0` in every case. |
| Worst-case single-atom tails allowed by the moments, `d = 1`, `k ∈ [2.05, 20]` | Maximum `n_sm/U_N = 0.21`, maximum `q₀ = 4.11`. The latter is a crude sum that double-counts mass; it exceeds 3.5 but stays below 5. |
| Geodesic moves `S → S′`: 97,833 random configurations plus hill-climbing, `d ≤ 4` | No violation. Maximum `\|Δp_in\|/η = 0.47` (limit 1.52). Fraction of budget used: `s₂b` 0.42, `s₂c` 0.33, Lemma 3.4(2) 0.13, `Δ_μ` 0.13. |
| One record replaced in `D₂`: 4,406 configurations | No violation. Maximum fraction of budget used: 0.29. |
| One record replaced in `D₁`: 306 pairs, norms up to `10²⁰⁰` | No violation. Maximum `\|ΔΓ₁\| = 0.020`, `d_R/η = 0.40`. |
| Full mechanisms with one record of size `10²⁰` to `10³⁰⁰` | Algorithm 1 released 3/3 at each size, in `D₁` and in `D₂`. Algorithm 2 released in its single run at each size. |
| Ill-conditioned neighbours in the code | **One-record release gap** at scale ratio `10⁻¹⁸` and below (R2-P2-6). |

These are searches in low dimension, not proofs. I did not run Algorithm 1 end to end at `k ∈ {4.5, 5}`, only its Stage 2 statistics. I did not test literal parameters for `k` near 2, where the required `n` is infeasible.

## 7. Novelty

Two further searches through December 2026 found no paper that proves or beats Theorem 1. The "to our knowledge" wording is appropriate. A search can miss work.

## 8. Conditions for acceptance

1. Redraw the case split as `max ≤ 1` versus `max > 1` (R2-P1-1).
2. Correct the Stage 2 runtime in Theorem 1 (R2-P1-2).
3. Correct `m₀`, `L₀` and the scale in Corollary 2.1 (R2-P1-3).
4. Fix the two arXiv IDs and the KMV and HKMN rows, and discuss KMV at line 33 (R2-P1-4).
5. Address the P2 items. Items 1, 2 and 4 are incorrect statements in the text and should not be skipped.
