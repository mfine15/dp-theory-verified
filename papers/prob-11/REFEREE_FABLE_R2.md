# Round-2 referee report: Open Problem #11, streaming-friendly matrix factorizations

Files reviewed: `SOLUTION.md` (sha256 `82bdb096…`), `verify.py` (sha256 `c3f2e27b…`), `REVISION_NOTES.md`, and my Round-1 report `REFEREE_FABLE.md`. I changed neither `SOLUTION.md` nor `verify.py`.

## Verdict: MINOR REVISION

The revision is serious and nearly complete. The main theorems (2, 3A, 4A, 4B, 5, 6A, 6B, 6C, 7) are correct as now stated, apart from the local points below, and the framing is now honest.

I cannot sign off on "all fixed", because **F4 is not fully repaired**. Theorem 3B(2) claims K ≥ 1 for every T ≥ 32, and this is false for T = 32, …, 43. The fix is one number (T ≥ 44).

There is also one reporting error in the numerical section (N2), and a few one-line corrections (N3–N6). None affects the main results, and no new proof idea is needed.

## Must fix

### N1. `A_univ` is still undefined for 32 ≤ T ≤ 43 (residue of F4)
*Location:* `SOLUTION.md:173-179`; repeated in `REVISION_NOTES.md` (F4) and in the `verify.py` docstring ("well-defined for all T").

The text says "For any integer T ≥ 32, let K := ⌊log₂(T/(4 log₂T))⌋ ≥ 1". K ≥ 1 needs T ≥ 8·log₂T.
- At T = 32 this reads 32 ≥ 40, so K = ⌊log₂ 1.6⌋ = 0.
- With K = 0, B_m divides by zero, there are no blocks, and the claim γ₂(A_univ) = 1 fails.
- The suite's own constructor rejects it: `workload_universal(32)` and `workload_universal(43)` both raise "too small for A_univ". The tests start at T = 128, so this was never triggered.

*Repair.* Replace "T ≥ 32" by "T ≥ 44". I checked every T from 44 to 200,000: K ≥ 1, all B_m ≥ 2, and ΣT′_m ≤ T, with no exceptions. The rest of the proof (the factor 2/3, the choice of m\*, and k_{m\*} ≥ T/(3K)) is correct.

### N2. γ₂ at T = 512 is hard-coded but reported as certified
*Location:* `verify.py:899` and `SOLUTION.md:438`.

The code reads `g2_u = exact_gamma2(...)[0] if T_u <= 300 else 1.0`. It then asserts |g2_u − 1| < 1e-4 and prints `gamma_2=1.0000`. The paper says γ₂ = 1.0000 was "certified" for T ∈ {128, 256, 300, 512}. For T = 512 nothing was computed.

The value itself is right: I computed 0.99999992 ≤ γ₂ ≤ 1.00000000. Either compute it or drop 512 from the claim.

## Should fix (one line each)

### N3. The strict inclusions in Theorem 4(1) need ranges
*Location:* `SOLUTION.md:219-231`.

The false chain is gone and the new inclusions are right, but "⊊" is stated with no range on b, s or A.
- For b = 1 and one channel per step, "1-banded L" and "0-state L" are both the diagonal matrices, so that inclusion is an equality.
- For b ≥ T, every causal L is b-banded, so there is equality again.
- The proof says strictness "follows from Part A". Part A separates costs only when b−1 is at least about 2⌈log₂T⌉. For smaller b, use L = P_T: it has state 1 but is not b-banded for 2 ≤ b < T.
- Mode II ⊊ unconstrained via Theorem 3 needs s ≪ T.
- Strictness holds for suitable workloads, not for each fixed A.

*Repair.* Say "strict for 2 ≤ b < T and s ≤ cT, for suitable A", and cite L = P_T.

### N4. Frobenius truncation in Theorem 3A(3) drops a constant
*Location:* `SOLUTION.md:164`.

Passing from T to T₀ cannot increase ‖L‖_F, but it can increase the *normalized* norm ‖L‖_F/√T, because the normalization becomes 1/√T₀. So Part A(2) does not transfer verbatim for γ_F. The bound for A_T carries an extra factor √(T₀/T) ≥ 1/√2. The ℓ∞ bound and all Ω(·) statements are unaffected.

### N5. The reference list splits one paper in two
*Location:* `SOLUTION.md:484, 486, 487`.
- `arXiv:2405.15913` **is** McKenna (2024), *Scaling up the Banded Matrix Factorization Mechanism for Differentially Private ML*. The list gives it once as an authorless "Streaming Linear Operators (2024)" and again as McKenna without an arXiv number. Merge them. Line 467 also cites both as if they were different works.
- `arXiv:2506.08201` should have its title and authors: Pillutla, Upadhyay, Choquette-Choo, et al., *Correlated Noise Mechanisms for Differentially Private Learning*.

### N6. One bias claim still lacks the σ factor (residue of C3)
*Location:* `SOLUTION.md:11`.

Summary item 1 says that even *with bias* the error is Ω(√(T/s)). The table, Theorems 2 and 3A, and §6 all carry min(1, σ_{ε,δ}). Add it here too, or say "for σ_{ε,δ} = Ω(1)".

## Status of every Round-1 item

| Item | Status | What I checked |
|---|---|---|
| F1, hierarchy | **Fixed**, see N3 | Both W^(w) counterexamples are stated. I re-derived the embedding s(L⁻¹A) ≤ (b−1)+s(A) and confirmed it on 40 random cases. |
| F2, K-frequency optimality | **Fixed** | Upper bound only, in the theorem, title and table. The no-cancellation condition and the Vandermonde argument are included. "Makes Σ\|c_j\|H_j ≫ γ₂" should read "can make". |
| F3, square root | **Fixed** | Now "up to an additive O(1)", with 1.25 vs. 2/√3 stated and tested. |
| F4, A_univ | **Partly fixed** | Divisibility is repaired. The range of T is wrong (N1). The range 1 ≤ s ≤ 2^{K−1} is now stated. |
| F5, Theorem 4B(1) | **Fixed** | I re-derived the integral and the final algebra. The whole chain holds numerically for all n ≤ 2000 and s ≤ n/2, including s = n/2. |
| F6, scope of 6A | **Fixed** | 0 < α ≤ 1 is stated, and cumulative momentum is explicitly excluded. |
| M1, set J | **Fixed** | Any nonempty J is allowed, and the proof does not use more. |
| M2, MIMO | **Fixed** | Definition 1.1 and Theorem 1 are correct for block inputs and outputs. |
| M3, Step 2 constant | **Fixed** | The new constant 3.58 < 4 is proved correctly. The largest numerical value I found is 2.03. |
| M4, sign of ω and real A | **Fixed** | The sign is right. Conjugate-closed and symmetrized cases are both correct. |
| M5, last dyadic shell | **Fixed** | For every T from 4 to 5000: at most 2⌈log₂T⌉ poles, all in (0, 1−1/T), and half-widths at most (1−λ)/4. |
| M6, Mode II label | **Fixed** | In the table, the heading and the theorem. |
| C1, streamability | **Fixed** | Summary item 3 says up front that qrank(A^(r)) = r ≫ polylog T and that the low-state case is open. The verdict is now "PARTIALLY RESOLVED". |
| C2, hidden memory | **Fixed** | Noise state and end-to-end state w−1 are reported together everywhere. |
| C3, noise multiplier | **Fixed**, see N6 | The weighted inequality is correct. |
| C4, continuous algorithms | **Fixed** | See the citation check below. "Information-theoretic" now appears only as a disclaimer. |
| C5, hidden constant | **Fixed** | I recomputed C₀ = 10.260, κ = 1.892, C″ = 146.9 and C′ = 1531.2, matching the paper. |
| Sharp-constant question | **Fixed** | Conjecture 9.1 and Question 5.10 are listed as open. |

## Citation check

I fetched four of the five arXiv papers and read the cited passages.
- **Andersson–Yehudayoff (2505.00181).** Lemma 1 and Lemma 7 are as described. Lemma 7 is stated for Toeplitz matrices, and the following remark says it holds for general lower-triangular matrices.
  - Only the *state* maps need to be continuous; the output maps may be arbitrary. Remark 1.2 can therefore drop "and output maps" and become stronger.
  - L here is T × m with several channels per step, a case their text does not cover. The Borsuk–Ulam proof works unchanged, but one sentence should say so.
- **McKenna (2405.15913).** Definition D.1 is the b-buffer Streaming Linear Operator, as cited.
- **Dvijotham et al. (2404.16706), Conjecture 9.1**, and **survey (2506.08201), Question 5.10.** Both exist and concern what the paper says.
- **Henzinger–Upadhyay–Upadhyay (2307.08970).** I checked only the title, authors and abstract this round.

## `verify.py`

It exits cleanly (about 70 s wall time) and all assertions pass. The numbers I compared in §5 match the output. The Round-1 complaints are addressed:
- The attack is now a real gradient optimizer. It reaches 3.063 at T = 64, close to my 3.055, and covers T = 256.
- Test 4 builds the actual Stieltjes measure. I confirmed independently that the weights sum to F(0)^{1/2} to 3·10⁻¹⁵, so no mass is lost.
- Pole counts respect the claimed bounds, Theorem 6B has a test, and the 5% slack is gone.

Optional improvements:
- `weights.append(max(0.0, w))` makes the later `weights >= 0` assertion vacuous. The most negative raw weight I saw was −4·10⁻¹⁷, so nothing is hidden, but the check should use the raw value.
- The only cost assertion in Test 4 is cost ≤ 1600·γ₂, while the observed ratio is at most 1.19. The random-measure loop asserts no cost bound. Use the proved bound 147·H_a, or a tighter regression threshold.
- The symmetrized real case of Theorem 6B (degree 4K⌈log₂T⌉, factor √2) has no test. I checked it by hand only.

## Conditions for acceptance

1. N1: change T ≥ 32 to T ≥ 44 in `SOLUTION.md`, `REVISION_NOTES.md` and the `verify.py` docstring. Ideally add T = 44 to Test 2B′.
2. N2: compute γ₂ at T = 512, or remove the claim.
3. N3–N6: the one-line corrections above.

With these made I would recommend **ACCEPT**. The changes can be checked by inspection and do not need another full review.
