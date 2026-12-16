# Round-2 Referee Report: Problem #29

**Date:** 2026-12-16
**Files audited (unmodified):** `SOLUTION.md` (sha256 `b1492a06…b590d`), `verify.py` (`4c89c805…7c718`), `REVISION_NOTES.md` (`de9448c8…14c929`), against `REFEREE_FABLE.md` (`04839cbb…b15845`)

## Verdict: MINOR REVISION

**All four Round-1 P0s are resolved, and I found no error in any theorem statement.** Theorem 1 is correct as written. Theorem 5b now has a complete proof for every η > 0. Corollary 4.1 is proved with the stated constants.

Five text corrections remain. None changes a result or a constant, and all fit in one short edit. **No third full review is needed**, only a check that the edits were made.

| # | Severity | Remaining item | Where |
|---|---|---|---|
| R2-1 | **P1** (new) | The comparison table says the AFKT23 lower bounds do not hold at L* = 0. They do. | §3 table, lines 96–97; also lines 20 and 101 |
| R2-2 | P2 (new) | KMS+21 Thm 5.1 is quoted with log^{1/2}(1/δ). The paper's bound gives log(1/δ). | Lines 48, 253 |
| R2-3 | P2 (new) | The Prop. 5a lower bound cites a fixed-dataset theorem for an i.i.d. claim. | Line 346 |
| R2-4 | P2 (new) | Thm 5b, padded case: the displayed product is 0.01786, which is not > 0.018. | Line 401 |
| R2-5 | P2 (new) | Thm 5b, Factor 1: the displayed derivative has the wrong sign. | Line 387 |

---

## Required corrections

### R2-1 (P1). AFKT23's adaptive lower bounds do hold at L* = 0

The new table enters "No" under "Holds at L* = 0?" for AFKT23 COLT Thm 9 and Thm 11. Both proofs build a zero-loss expert:

- **Thm 9** (arXiv v3 Thm 4, App. C.1): "there is an expert that achieves optimal loss, that is, for some x* … Σ_t ℓ_t(x*) = 0". For larger ε the remaining losses are set to zero, which keeps L* = 0. The exception is ε ≥ log T / T^{1/4}, where the proof switches to the non-private bound.
- **Thm 11** (arXiv v3 Thm 6, App. C.3): "there is an expert (S, v) such that Σ_t ℓ_t(S, v) = 0".
- **Li–Ye** say so directly in the remark after Lemma C.2: "While the theorem statement does not explicitly state that L* = 0, the proof actually constructs a realizable input sequence."

This matters because the table is the paper's main positioning against prior work, and Round 1 faulted the paper for misreporting exactly this literature.

**Fix:**
- Change both entries to "Yes (by construction)", with the ε caveat for Thm 9.
- In line 101, extend "neither strictly dominates the other" to AFKT23.
- In line 20, say Theorem 1 improves AFKT23 *in rate, for L* ≈ T/2*.

### R2-2 (P2). KMS+21 δ-dependence

Their Theorem 5.1 reads O(L‖θ*‖·(1/√n + √(p^{1/2} ln²(1/δ) ln(1/β)/(εn)))). After the square root this is **ln(1/δ)·ln^{1/2}(1/β)**, not log^{1/2}(1/δ). The log T factors that Proposition 4 removes appear only in the detailed version, Theorem C.1 (⌈lg n⌉ and ln(n/β)), so cite that too. The comparison then favours Proposition 4 slightly more, since it has log^{1/4}(1/δ).

### R2-3 (P2). Proposition 5a lower bound: citation does not match the use

Bassily–Smith–Thakurta Thm 5.3 gives, for each algorithm, a hard *fixed dataset*. The proof here needs an *i.i.d.* stream from P_μ with known ‖μ‖ = r. The claim is true, but that step is not covered by the citation.

The paper's own lemmas close it. Take v_{t,j} = y_{t,j}/√d with y_{t,j} = ±1 of mean s·u_j, u_j i.i.d. ~ Beta(2,2) on [−1,1], and s = min(1/2, √d/(2εT)).

1. The scaled Lemma 1.1 gives E⟨μ, x̄⟩ = Σ_t E[S_t], where S_t = (s²/√d) Σ_j x̄_j w_j (y_{t,j} − s·u_j) and 0 ≤ w_j ≤ 1/4.
2. For the resampled version S′_t: E[S′_t] = 0, E[(S′_t)²] ≤ s⁴/(16d), and |S_t|, |S′_t| ≤ s²/2.
3. Lemma 1.3 gives E[S_t] ≤ s²(ε/(2√d) + δ).
4. Since E‖μ‖ ≥ 3s/8, E[R_T] ≥ T·s·(3/8 − sTε/(2√d) − sTδ) ≥ **(1/32)·min(T, √d/ε)** for δ ≤ 1/(8T).

I checked the scaled identity by quadrature (agreement to about 1e-11) and the final constant on 100,000 random (T, d, ε) triples. Either include this argument or cite a distributional lower bound.

### R2-4 (P2). Theorem 5b, padded constant

Line 401 writes (0.31)(0.48)(0.12)/L > 0.018/L, but 0.31 × 0.48 × 0.12 = 0.017856. Use the 0.317 already established for Factor 1: 0.317 × 0.48 × 0.12 = 0.01826 > 0.018. The theorem's constants are unaffected.

### R2-5 (P2). Theorem 5b, Factor 1 sign

The derivative is φ(−1 − y/σ) − φ(1 − y/σ). Line 387 prints its negative and then says it "has the sign of −y". At y/σ = 0.5 the true derivative is −0.2225 and the printed expression is +0.2225. The conclusion, that the mass is maximized at y = 0, is correct.

---

## Status of every Round-1 finding

### P0

| Finding | Status | Evidence |
|---|---|---|
| P0-1 KMS+21 and Theorem 4 | **Resolved**, except R2-2 | Retitled as a log-T-free proof of the KMS+21 rate. "Breakthrough" and "strictly beats" are gone. AKLT24 Table 1 is credited and matches the source. |
| P0-2 Li–Ye and AFKT23 Thm 11 | **Resolved**, except R2-1 | Li–Ye Thm 1.3/C.6 is quoted exactly: rate, N ≥ 2T, ε ≤ 1, δ ≤ T⁻³, L* = 0. COLT and arXiv numbering both confirmed. Novelty is correctly limited to the log N dependence, δ range and constants. |
| P0-3 Li–Wang–Ye Thm 1.2 | **Resolved** | Both bounds match Thm 1.2 and Cor. E.13, including the dual-dimension dependence. Theorem 3b is removed; open questions 2 and 3 are rewritten correctly. |
| P0-4 Theorem 5b | **Resolved**, except R2-4 and R2-5 | New proof is complete (see below). Check 7 now fails when the attack is removed. |

### P1

| Finding | Status | Evidence |
|---|---|---|
| P1-1 Lemma 1.3 conditioning | **Resolved** | Applied once, unconditionally, in Theorem 1 and Corollary 1.1. |
| P1-2 "Tight" in Cor. 1.1 | **Resolved** | Removed; √k gap stated as an open problem. |
| P1-3 Theorem 3a → Prop. 3 | **Resolved** | VC in the √T term, lower bound limited to VC = Θ(d_L), hindsight comparator added. Moran–Yan App. B does use Li–Wang–Ye Thm 3.6 as described. |
| P1-4 Three-way separation | **Resolved** | Retracted. Suggestion: in line 232, name AFKT23's *proper* oblivious bound, since the bounds listed just above are improper. |
| P1-5 Corollary 4.1 | **Resolved** | MGF proof is correct (see below). |
| P1-6 N condition | **Resolved** | Now N = Ω̃(1/ε²). |
| P1-7 Agarwal–Singh | **Resolved**, except R2-3 | Thm 3.4 is quoted correctly. Both halves of Section 6 now concern the same algorithm. |
| P1-8 `verify.py` | **Resolved** | Accurate docstring, positive bounds, multiple seeds, working negative controls. |

### P2

All ten items and the citation-audit items are addressed. I confirmed items 1–9 in the text, and a search found no leftover "breakthrough", "razor-sharp", "three-way", "tight" or exclamation marks.

---

## Re-derivation of the changed proofs

**Theorem 1, Step 3: correct.** For fixed (u, X₋ₜ, X_t, X′_t), both S_t and S′_t are the same function of the transcript, so adaptive DP applies. The mixing law is the same in both worlds, so averaging preserves (ε,δ)-indistinguishability. E[S′_t] = 0 holds because q(X^{(−t)}) is independent of X_t given u. The same argument works for Corollary 1.1 with k rows swapped.

**Theorem 5b: complete for all η > 0.**
- The node decomposition holds for every m, odd and even. Y_m is fixed before Z_{1,2m} and Z_{0,4m+2} enter, and those two are independent of it.
- Given S_m, the two noises are independent and both factors have sign −sign(S_m), so each block contributes a non-negative amount.
- Anti-concentration is uniform in Y_m. This replaces the occupation-time argument that Round 1 said was missing, and it covers arbitrarily large η.
- Ties have probability zero. The regret identity now has the correct + |G_T|.
- The bound min(1, cu) ≥ min(1, c)·min(1, u), the constant-adversary bound (5), and the three-way split on η are all correct.

**Corollary 4.1: correct.** Jensen is applied in the right direction, Hoeffding gives ηB²/8, the choice of η is optimal, and the three cases give 3.54 < 4, 5.42 < 6 and the trivial bound.

**Proposition 4: correct.** Case 2 now sums to 2 + 2√2 < 5, and the mean-zero term is kept until expectations are taken.

---

## Independent checks

Run on copies in a scratch directory under `/tmp`.

| Check | Result |
|---|---|
| Theorem 1 / Cor. 1.1 final inequality, 200,000 random (T, N, k, ε) | 0 violations; minimum ratio 1.043 |
| Cor. 4.1 final inequality, 200,000 random tuples | 0 violations; maximum ratio 0.530 |
| Prop. 4 final inequality, 200,000 random tuples | 0 violations; maximum ratio 0.515 |
| Theorem 5b per-block bound by quadrature, over a grid of Y_m and ησ ∈ [10⁻³, 10⁴] | Exact value ≥ 5.0× the bound (unpadded), ≥ 34× (padded, L = 5, 13, 30) |
| Theorem 5b, separate tree implementation, 8 settings × 2 variants, η√(Tσ) from 0.01 to 10⁴ | Combined bound holds in all 16 |

Round 1's two failing cases now clear the bound easily. In the separate implementation, the unpadded dyadic regret is **710** for (T=4096, σ=20, multiplier 10) and **2820** for (T=16384, σ=3, multiplier 3000), against combined bounds of 13.5 and 10.4.

### `python3 verify.py`

Exit code 0, all 7 checks PASS, 39 s.

Mutation tests, each on a copy:

| Mutation | Result |
|---|---|
| 5b attack → random ±1 signs | **Fails**, as it should (passed in Round 1) |
| 5b attack → g ≡ 0 | **Fails** (passed in Round 1) |
| 5b attack → constant +1, or sign flipped | **Fails** (both) |
| Lemma 1.3 coefficient 2ε → ε | **Fails** |
| Theorem 1 constant 0.0155 → 0.0160 | **Fails** |
| MWU made non-private (η = 2) | **Fails** |
| Cor. 4.1 noise correction dropped | **Fails** |
| Prop. 4 constant 5 → 2 | **Fails** |
| 5b attack moved to round 4m+1 or 4m+3 | Passes (not a defect, see below) |

**The last row is not a repeat of the Round-1 bug.** The new attack uses the sign of the previous iterate, not a difference, so it has real signal at any round. At (4096, 20, 10) its loss is 649 at the correct round and 345, 600 and 507 at the other three, all above the bound of 92. The correct round is checked separately by the node-membership test.

**Optional improvements to `verify.py`:**
- **Check 4b comparator.** It takes the best *unburned* expert, not the best overall, which can understate regret. It made no difference in the shipped play order (5 of my seeds). It did when each epoch's picks were played in reverse (for example 100 → 138).
- **Check 4b margin.** The 0.7 threshold (about 110) is tight. My 5 seeds averaged 110, against the shipped 96.5. The conclusion holds, since 110 is well below 157, but use more seeds and a looser threshold.
- **Check 5.** The "loss equivalence" loop is a tautology: it tests 1[ℓ ≠ 0] = ℓ for binary ℓ.

---

## Citation check

Read directly this round: Li–Ye `2610.29575`, Li–Wang–Ye `2510.00574`, Agarwal–Singh `1701.07953`, Kairouz et al. `2103.00039`, AFKT23 (arXiv v3 and COLT), AKLT24 `2406.03620` Table 1, Moran–Yan `2610.23160` App. B, Bassily–Smith–Thakurta `1405.7085`, and the abstract of Dharangutte–Sanyal `2610.41980`. All are attributed correctly except as noted in R2-1, R2-2 and R2-3. Other citations were not re-checked.

Two further searches found no earlier Ω(√T·log N/ε) adaptive lower bound. That supports novelty but does not prove it.

## To reach ACCEPT

Make the five edits above. R2-1 is the one that matters for how the contribution is judged.
