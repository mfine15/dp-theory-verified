# Referee report: Open Problem #11, streaming-friendly matrix factorizations

Files reviewed: `SOLUTION.md` (sha256 `cee4703c…`) and `verify.py` (sha256 `def0aef0…`).

## Verdict: MAJOR REVISION

**The main negative theorem is correct.** Theorems 2 and 3A give a 0/1 Toeplitz workload with γ₂ = Θ(log T) on which every s-state linear noise generator costs Ω(√(T/s)). I found no gap in that proof, and an independent gradient attack did not violate the bound.

The paper is not acceptable as written, for three reasons:

1. **Some stated claims are false.** These are the displayed hierarchy in Theorem 4, the "K-frequency workloads admit optimal factorizations" claim in the summary, and "achieved by the square root" in Theorem 3A(1). The universal matrix in Theorem 3B(2) is also ill-defined for most T.
2. **The closest prior work is not cited.** Andersson–Yehudayoff, *On the Space Complexity of Online Convolution* (arXiv 2505.00181), already has the rank lower bound and the Mode-I inequality, and for a stronger class of algorithms.
3. **"Completely resolve" / "PROVED (Full)" is too strong.** The hard workload is itself not computable in small state. The question for workloads that are streamable remains open, as §6.5 partly concedes.

Every false statement has a local repair, given below. None affects Theorems 2 or 3A(2).

## Theorem-by-theorem soundness

| Item | Status | Comment |
|---|---|---|
| Thm 1, s(M) = qrank(M) | **Holds** | Classical. Multi-output R is not covered by Def. 1.1 (M2). |
| Mode-I inequality, qrank(A) ≤ s(L)+s(R) | **Holds** | Already known (A–Y, Lemma 1). |
| Thm 2, tail-nuclear-norm bound | **Holds** | Constants correct. The hypothesis on J is not needed. |
| Thm 3A(1), γ₂(A^(r)) = γ₂(P_{2B}) | **Holds** | The sentence "both achieved by the square root" is **false** (F3). |
| Thm 3A(2), lower bound | **Holds** | The central result. |
| Thm 3A(3), corollaries | **Holds** | Needs a padding remark when 2r ∤ T. |
| Thm 3B(1), block workload | **Holds** | Including the projection upper bound. |
| Thm 3B(2), universal matrix | **Gap** | Ill-defined as written (F4). Repairable. |
| Thm 4, displayed hierarchy | **False** | Counterexample in F1. |
| Thm 4A, banded lower bounds | **Holds** | All four constants checked. |
| Thm 4B(1), Mode-I bias | **Holds, proof slip** | Last inequality fails at s = n/2 (F5). The claim is still true. |
| Thm 4B(2) / 6C, sliding windows | **Holds** | But see C2 on what Mode II omits. |
| Thm 5, spectral envelope | **Holds** | An upper bound only, not a "characterization". |
| Thm 6A, completely monotone | **Holds** | Proven constant is about 2300. Claimed scope is too wide (F6). |
| Thm 6B, as stated in §4 | **Holds** | Sign error in ω. Real A needs a remark (M4). |
| Thm 6B, as "optimal" in the summary | **False** | F2. |
| Thm 7, HODLR | **Holds** | Loses √q·log T, so it is not O(1)-optimal. |

## Errors that must be fixed

### F1. The displayed hierarchy in Theorem 4 is false
The text states: Banded (L **or** R) ⊊ Mode-I s-state ⊊ Mode-II s-state.

*Counterexample.* Take A = W^(w), L = I, R = W^(w).
- L is 1-banded, so this is a "banded L" factorization.
- Here s(R) = w−1. By the paper's own Theorem 4B(1), no exact Mode-I factorization of W^(w) has s(L)+s(R) < w−1.

Taking R = I, L = W^(w) is worse: it is "banded R" but not in small-state Mode II either.

*Repair.* Banded L is contained in Mode II. If the banded factor is square and invertible, the other factor has state at most (b−1)+s(A). So banded ⊂ Mode I holds with state b−1+s(A), and only usefully for workloads with small s(A).

### F2. "K-frequency workloads admit O(K log T)-state optimal factorizations" is false
This appears in the summary table and in the title of Theorem 6. Theorem 6B proves only the upper bound C″·Σ|c_j|H_j. No matching lower bound is given, and none can hold in general.

*Refutation.* Choose T distinct nodes in [0,1]. The Vandermonde matrix is invertible, so every real sequence (a_0,…,a_{T−1}) is a signed combination of T moment sequences. Grouping by sign gives a = a⁺ − a⁻ with both parts completely monotone. So **every real Toeplitz workload is a K = 2 instance** with ω₁ = ω₂ = 0 and c = (1, −1). The summary claim would then give every Toeplitz workload an O(log T)-state optimal factorization, contradicting Theorem 3A.

Theorem 6B itself survives, because cancellation makes Σ|c_j|H_j much larger than γ₂(A).

*Repair.* Add the hypothesis Σ|c_j|H_j = O(γ₂(A)), or claim optimality only for the interleaved family. Even there the bound is O(log T) against γ₂ = Θ(log(T/r)), so it is O(1)-optimal only when r ≤ T^{1−Ω(1)}. Using L(z^r) with r independent copies gives O(r·log(T/r)) state and O(log(T/r)) error directly.

### F3. The square root does not attain γ₂(A^(r)) or γ_F(A^(r))
At 2B = 2, the square root costs 1.25 while γ₂(P₂) = 2/√3 ≈ 1.1547. Replace "achieved by" with "achieved up to an additive constant by".

### F4. A_univ is ill-defined
Block m needs 2^{m+1} | T′, but T′ = 2⌊T/(2K)⌋ does not guarantee this.

*Example.* T = 256 gives K = 3 and T′ = 84, and 84 is not divisible by 8 or 16. Among T = 2⁶,…,2²⁰, the construction works only for T = 2⁶, 2⁷, 2¹⁰ and 2¹⁴.

`verify.py` hides this by testing a different matrix: four blocks of size 64 with r ∈ {2,4,8,16}.

*Repair.* Use block sizes T′_m = 2^{m+1}·⌊T/(K·2^{m+1})⌋. The choice of K ensures T/(K·2^{m+1}) ≥ 2, so the stated asymptotics survive. Also replace "for all s" in the summary with "for all 1 ≤ s ≤ 2^{K−1} = Θ(T/log T)".

### F5. Last inequality in the proof of Theorem 4B(1)
The step 1/(s+1) − 1/(n+1) ≥ 1/(2(s+1)) needs s ≤ (n−1)/2, but the claim covers s ≤ n/2. For n = 4, s = 2 it reads 0.133 ≥ 0.167. The theorem remains true: I checked the exact singular values for all n < 400 and all s ≤ n/2. Either assume s ≤ (n−1)/2 or keep the slack from σ_m ≥ (2n+1)/((2m−1)π).

### F6. Theorem 6A does not cover the DP-SGD momentum workload
The text says the theorem subsumes "DP-SGD momentum β^k". The momentum workload in the literature (Kalinin–Lampert) has a_k = Σ_i α^i β^{k−i}. For α = 1, β = 0.9 this is 1, 1.9, 2.71, …, which is increasing and therefore not completely monotone. The listed coefficients C(k+α−1, k) are likewise completely monotone only for 0 < α ≤ 1. State both restrictions.

## Conceptual objections

**C1. The counterexample is not itself streamable.** A^(r) has qrank r ≫ polylog T, so computing A^(r)x exactly already needs r numbers of linear state. The theorem is non-trivial because it charges only the noise. However, the natural practical question is whether workloads with s(A) = polylog T admit O(1)-optimal polylog-state factorizations, and that is **not** resolved. Theorem 7 gives only O(√q·log T). This belongs in the abstract, not in §6.5.

**C2. Mode II hides memory.** For sliding windows, the O(log w) figure counts the noise state only. Producing W^(w)x + Lz exactly still needs w−1 stored inputs. Calling this an "exponential Mode-I vs. Mode-II separation" mostly restates that W^(w) has large qrank. Report end-to-end state alongside noise state.

**C3. The bias bound omits the noise multiplier.** Actual error is about σ_{ε,δ}·‖L‖‖R‖ + bias. The unweighted inequality gives only min(1, σ_{ε,δ})·(1−s/r)₊√(T/2r). The claim that "even biased mechanisms cannot beat Ω(√(T/s))" needs σ = Ω(1) or this factor.

**C4. The lower bound covers linear generators only.** It does not cover arbitrary samplers of N(0, LLᵀ), and "information-theoretic" in §6 should be removed. The authors can strengthen this cheaply: the Borsuk–Ulam argument of Andersson–Yehudayoff shows that any algorithm with a *continuous* state map computing Lz needs at least qrank(L) real numbers. Combined with Theorem 2, this extends Theorem 3 to continuous nonlinear generators.

**C5. Hidden constants.** Multiplying the constants in the proof of Theorem 6A gives C′ ≈ (4π√2/√3)·(1/0.528)²·6·(1+3π) ≈ 2300. The observed ratios near 1.0–1.2 are numerical evidence, not consequences of the theorem. I found no stability problem: the poles stay at distance Ω(1/T) from the unit circle and Re L > 0.

## Minor points

- **M1.** In Theorem 2, J need not precede the blocks. The proof never uses it.
- **M2.** Definition 1.1 allows one scalar output per step, but R emits |C_t| outputs. Allow H_t with |C_t| rows so that s(R) is defined.
- **M3.** Step 2 of Theorem 6A: the two displayed bounds imply the constant 6.33, not 6. The inequality with 6 is true numerically (the largest ratio I found was 1.0).
- **M4.** In Theorem 6B, the symbol of e^{iωk}a_k is A(e^{i(θ+ω)}), not θ−ω. For real A, either require conjugate-closed frequencies or split into real and imaginary parts, which doubles the state.
- **M5.** Step 4: for T not a power of two, the last pole can exceed 1−1/T. Intersect the last cell with [0, 1−1/T].
- **M6.** The summary should say that Theorem 6A is a Mode-II result in general. Polynomial decay, for example, has large qrank.

## What I checked independently

1. **Attack on Theorem 3.** I ran L-BFGS with analytic gradients over s-state L with the optimal R, on A^(r) and the block workload.

   | Workload | T | r | s | Lower bound | Best found | L = I |
   |---|---|---|---|---|---|---|
   | A^(r) | 64 | 4 | 2 | 1.414 | 3.055 | 4.000 |
   | A^(r) | 64 | 8 | 2 | 1.500 | 2.543 | 2.828 |
   | A^(r) | 128 | 4 | 2 | 2.000 | 4.208 | 5.657 |
   | A^(r) | 64 | 4 | 4 | 0 | 1.732 | 4.000 |
   | block | 64 | 8 | 2 | 1.500 | 1.816 | 2.000 |
   | block | 128 | 4 | 2 | 2.000 | 2.914 | 4.000 |

   There were no violations. At s = r the cost falls almost to γ₂ (1.7045 for A^(r)), so the state threshold is real.

2. **The actual Theorem 6A construction.** I built ν by integrating the boundary density for 300 random atomic measures, including atoms at 0 and 1 and T not a power of two. |L|/|F|^{1/2} stayed in [0.894, 1.136], against the claimed [0.528, 1.472]. The envelope ratio was at most 2.10 (claimed 10.26), and cost/Σa_k/(k+1) was at most 1.001.

3. **Theorem 6B.** Using cepstral spectral factorization with K ∈ {2, 3, 8} and random complex weights, cost/Σ|c_j|H_j was at most 0.46.

## Does `verify.py` test the theorems?

It runs cleanly (about 50 s, all assertions pass) and reproduces the reported tables. It is weak evidence for the theorems.

- **Reported "empirical optimization" that did not happen.** The optimizer is skipped for T > 128, so the reported 8.000 at T = 256 is just L = I. For smaller T it runs Powell with at most 400 evaluations on up to 640 parameters, and it returned L = I in every row. My optimizer reaches 3.055 where the suite reports 4.000.
- **Test 2C cannot fail in practice.** It uses random L and R, and the smallest margin is +4.23 over a bound of 1.25.
- **Test 4 does not test Theorem 6A.** It fits weights by L-BFGS against |A_T| rather than building the Stieltjes measure, and it asserts only qrank(L) ≤ s. No cost ratio is asserted.
- **The filters in Tests 3 and 5 exceed the claimed state bound.** The theorem says s ≤ 2⌈log₂T⌉ = 16 at T = 256, but the code uses 17 poles. At w = 128 the bound is 14 and the code uses 15. The code uses a different partition from the proof.
- **Theorem 6B has no test at all.**
- **Test 2B′ tests a different matrix** from the one defined in the theorem (F4).
- **Test 6 allows a 5% tolerance** on the q = 3 cost bound.
- Tests 1 and 2B and the singular-value check in Test 5 are genuine.

## Novelty against the literature

I read the relevant parts of the papers below directly. My search was not exhaustive, so "appears new" means I found no earlier statement.

| Claim | Status |
|---|---|
| State dimension = off-diagonal rank (Thm 1) | **Known.** Classical realization theory. In the DP setting, Andersson–Yehudayoff Lemma 7 proves the Hankel-rank lower bound for all *continuous* algorithms, and remarks that it extends to general lower-triangular matrices. |
| s(A) ≤ s(L)+s(R) (Mode I) | **Known.** Andersson–Yehudayoff, Lemma 1. |
| "No unified model before this work" | **Incorrect.** See Andersson–Yehudayoff, and the b-buffer Streaming Linear Operators in arXiv 2405.15913, Def. D.1. |
| Error lower bound under a state budget (Thm 2) | **Appears new.** Andersson–Yehudayoff treat exact computation of a fixed matrix and do not bound the best error over all s-state factorizations. |
| Polynomial separation for Toeplitz workloads (Thm 3) | **Appears new.** The main contribution. |
| Banded vs. rational on prefix sums (Thm 4A) | **Partly known.** The √(n/b)-type upper bound for banded Toeplitz, and its suboptimality, are discussed in the survey arXiv 2506.08201 (§2). The lower bound for all non-Toeplitz banded factors appears new, though short. |
| γ₂ ≍ Σa_k/(k+1) for completely monotone workloads (Thm 6A(1)) | **Partly known.** Henzinger–Upadhyay–Upadhyay (arXiv 2307.08970) give γ₂ bounds for monotone Toeplitz workloads, including exponential and polynomial decay and sliding windows. Their general lower bound is only a constant, so the two-sided form appears new. It must be compared explicitly. |
| O(log T)-state near-optimal BLT (Thm 6A(2)) | **Partly known for prefix sums.** Dvijotham et al. (arXiv 2404.16706) get additive error with O(log²T) state, and a (1+o(1)) factor with Õ(log T) state using a non-Toeplitz construction. An O(1) factor in O(log T) state already follows from the binary tree. The extension to all completely monotone workloads by Stieltjes square roots appears new. |
| K-frequency and sliding-window noise filters (Thms 6B, 6C) | **Appears new.** Moderate extensions of Theorem 5. |
| HODLR factorization (Thm 7) | **Incremental.** Dyadic decomposition plus the standard γ₂ ≤ √rank·‖·‖_max bound. |

**Not resolved by this work.** Conjecture 9.1 of Dvijotham et al. and Question 5.10 of the survey ask whether O(log n) buffers reach the *sharp* rate log(n)/π. Theorem 6A gives only a constant factor. The paper should say so.

## Conditions for acceptance

1. Correct F1–F6.
2. Cite Andersson–Yehudayoff, the SLO definition, Henzinger–Upadhyay–Upadhyay and Conjecture 9.1, and rewrite the "Before" column.
3. Restate the verdict as: *the universal question is answered negatively for linear noise generators; the case s(A) = polylog T remains open.*
4. Add the σ_{ε,δ} factor to the bias claims, and report end-to-end state for sliding windows.
5. Replace Tests 2A, 2C and 4 with a working optimizer and the actual Theorem 6A construction, and add a test for Theorem 6B.
