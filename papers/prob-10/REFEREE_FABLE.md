# Referee report: Open Problem #10 (turnstile count-distinct under continual observation)

## Verdict: MAJOR REVISION

The submission does not close the event-level gap [T^{1/4}, T^{1/3}], and it says so honestly. Nothing in it makes the central upper or lower bounds wrong. Three things block acceptance:

1. **Theorem 1C is presented as a new algorithm, but Algorithm C is essentially Algorithm 3 of JKRSS'23.** Only the instance-wise statement of the error bound is arguably new.
2. **The proof of Theorem 4 fails as written, in both parts.** It can be repaired; a repair is given below.
3. **Theorem 5 is over-claimed.** The Parity-Fourier bound does not rule out additive-counter deconvolution, and it is proved only for Tε = O(1).

Theorem 3, the two-phase barrier, is correct for Phase-2 outputs and is the real contribution. The closest prior barrier (Henzinger–Sricharan–Steiner 2024) is not cited anywhere.

## Soundness by theorem

| Result | Status | Comment |
|---|---|---|
| 1A Checkpoint batching | **Holds** | Known bounds |
| 1B Flippancy truncation + tree | **Holds** | Essentially JKRSS'23 Alg. 1 / Thm 3.2 / Cor. 3.8 |
| 1C Adaptive tail flippancy | **Holds** (privacy and accuracy) | Algorithm is JKRSS'23 Alg. 3. One impossible example |
| 2 Item-level T^{1/3} | **Holds up to logs** | Known. The "barrier" corollary is immediate from the definition |
| 3 Two-phase T^{1/4} barrier | **Holds for Phase-2 outputs** | Summary over-claims the scope |
| 3 K-phase extension | **Gap, easy fix** | Private toggles of publicly-low items are not counted |
| 4(1) Reduction to P(n,T) | **Gap, fixable** | The hashing note does not work |
| 4(2) Reduction to A_1 | **Gap, fixable** | A_1 is run on a target it is not defined for |
| 5(1) DLap deconvolution | **Holds** | Identity and variance checked by hand and numerically |
| 5(2) Tree deconvolution | **Heuristic, not a theorem** | Covers only specific constructions |
| 5(3) Parity-Fourier | **Proved only for Tε = O(1)** | Does not imply the claimed barrier |
| 5(4) Non-additive escape | **Holds on the toy family only** | Not DP or unbiased on general streams |

## Critical checks

### Theorem 1C: does Algorithm C leak u*? No.

- **Other items are unaffected.** Under item-level add/remove, f_t(v), and hence the truncated contribution p_t^L(v), is a function of v's own events only. No v ≠ u* changes.
- **N_t(w) has sensitivity 1 at every t**, and is monotone in t. Under item- or event-level *replacement* it is 2, so the constants double.
- **Each tree is safe.** p^L(u*) has at most w+1 nonzero increments, and every dyadic node changes by at most 1. The squared sensitivity is at most (w+1)(L+1).
- **Switching levels leaks nothing.** All J+1 trees run on the whole stream whatever w_t is. The output is post-processing of (all tree transcripts, all halting times), each of which is private under composition. No tree is started, stopped or re-fed at a jump.
- **Accuracy holds.** The step "τ_{j*} = Õ(W*)" is asserted without proof but is true. If j* is above the first dyadic scale ≥ w*, then τ_{j*−1} < 2N(w_{j*−1}) ≤ 2N(w*) ≤ 2W*, and τ_{j*} ≤ √2·τ_{j*−1} when the E_j term dominates. Please add this. Also define τ_J := E_J, which the proof uses but never defines.

**Wrong example.** "k items each flipping Θ(T) times" is impossible for k = ω(1), since Σ_u f_T(u) ≤ T. It should read Θ(T/k).

**Missed corollary.** If K_t is the total flippancy, N_t(w) ≤ K_t/(w+1), so W_t* = O(K_t^{1/3}/ε^{2/3} + 1/ε). One mechanism therefore recovers both the JKRSS max-flippancy bound and the HSS'24 total-flippancy bound. That is a better selling point than the current one.

### Theorem 3: is the T^{1/4} barrier right? Yes, for Phase-2 outputs.

- **Sensitivity.** 1[c > k] and 1[c+1 > k] differ only at k = c, so one Phase-1 event changes at most one entry of the entire array. ℓ2-sensitivity is 1 (add/remove) or √2 (replace), independent of |U|, |H| and multiplicities. For the "c ≠ 0" convention two entries change, so it is √2 and 2; the paper's "apply identically" is off by that constant.
- **Array error.** At a fixed t the sum uses one entry per u ∈ H, so it is N(0, |H|σ²) with |H| < √T. That gives T^{1/4}·√log/ε. Reusing entries across t is harmless, because the union bound needs only marginals.
- **Low-activity error.** u* ∈ L changes at most √T Phase-2 increments, and each node changes by at most 2. The tree error is Õ(T^{1/4}/ε).
- **Balance.** A general split w gives √w/ε + √(T/w)/ε, minimised at w = √T. It holds for arbitrary public Phase-2 streams fixed independently of the mechanism's noise.

**Scope errors to fix.**
1. The theorem bounds error only for t in Phase 2. The executive summary drops this. Without it the claim is the whole open problem: take Phase 2 empty and Phase 1 arbitrary. The barrier covers reductions that use only Phase-2 outputs.
2. Phase 2 must be oblivious. An adaptively chosen Phase 2 can correlate with the reused noise Z_{u,k}. State this.
3. The H/L split uses the total m_2(u), so the mechanism needs Phase 2 in advance. Splitting on running public activity removes this.

**K-phase gap.** The proof ignores private events on u* in later phases. An item with zero public activity can have Θ(T) differing increments (example: +1, then (+1,−1) repeated, versus the same stream without the first event; 101 of 101 increments differ). *Fix:* collapse each private phase to one increment at its public end. The support is then at most w + K ≤ 2√(TK), and (TK)^{1/4}/ε follows. I checked this bound on 3,000 random instances with no violation; the uncollapsed version violates it.

### Theorem 2

The reduction and the balance n ≈ √M ≈ T^{1/3} are correct. State the bound as Ω̃ (JKRSS does) or cite the exact log-free theorem and its δ range. The corollary that an item-level-private algorithm cannot beat the item-level lower bound is a tautology, not a structural barrier.

### Theorem 4: gaps and a repair

**Part 2 as written fails.** A_1 estimates 1[c_t > 0] for a ±1 stream. The proof runs it on 1[c_t > 0 ∧ m_t > w], for which A_1 has no guarantee. Re-encoding that target as a stream breaks event adjacency, because the crossing time of m_t = w is private. With w = 4, the neighbours (+1,+1,−1,+1,(−1,+1)^8) and the same stream minus its first event give truncated targets with 16 differing increments. Also, "m_t + Lap(1/ε) > 3w/4" with fresh noise at each t is not private over T steps; AboveThreshold is required.

**Part 1's note fails.** Hashing into O(n log T) buckets mixes light items into heavy slots, so a bucket's count is not any item's count. Pairwise-independent collisions also lose a 1/log T fraction of the heavy items.

**Repair (works for both parts).**
1. For each item, run AboveThreshold on m_t(u), which has event-level sensitivity 1, with threshold 3w/4. Let s_u be its halting time. W.h.p. all m_{s_u}(u) lie in [w/2, w], so at most 2T/w items activate. Items never seen activate with probability e^{−Ω(εw)}.
2. Split on the *released* time s_u, not on m_t > w: light part 1[c_t > 0 ∧ t < s_u], heavy part 1[c_t > 0 ∧ t ≥ s_u].
3. Conditioned on {s_u}, the light part has at most w + 2 differing increments for u*, so the tree bound applies.
4. At time s_u, feed the slot (or a fresh A_1) c_{s_u}(u) unit updates padded with ⊥ to the fixed length w, then u's later events. Conditioned on s_u, neighbouring inputs stay event-neighbours. Total length is O(T).
5. The activation times are independent of the randomness of the tree and of A_1 or P, so oblivious privacy and accuracy suffice.

The stated exponents then follow: T^{1/4+α/2}, and o(T^{1/3}) for α < 1/6. In Part 1 take n = T^{1/3+ξ} for small ξ > 0. "Exact reduction" is fair for P(n,T), but A_1 is only a *sufficient* condition.

### Theorem 5

**Part 3 does not give the claimed barrier.** Small |E(−1)^{Z_t}| does not force a large deconvolver. Counterexample: Z ∈ {0,1} with P(Z=1) = 1/2 − h has parity 2h, yet g(y) = 1 − (−b/a)^y for y ≥ 1, g(y) = 0 for y ≤ 0 (a = 1/2 + h, b = 1/2 − h) is exactly unbiased for 1[c > 0] on all of Z, with sup|g| < 2 for every h > 0. At h = 0.001 the parity is 0.002 and sup|g| = 1.996. This Z is not itself a DP counter; it shows only that the inference "small parity ⇒ large M(T)" is invalid. So "additive-counter deconvolution ruled out" must be withdrawn or given its own proof.

**Part 3's proof covers only Tε = O(1).** DP gives |f(w) − f(w^{⊕k})| ≤ (e^ε − 1)(1 + f), and f can be as large as e^{Tε}. The bound |∇f| ≤ ε needs f = O(1). At fixed ε and T → ∞ the statement is unproved, so "100% rigorous" is wrong. The explicit constant is also false for larger ε. My LP at ε = 3, T = 6 gives η* = 0.634 > ε/(2√T) = 0.612; at ε = 5, T = 10 it gives 0.883 > 0.791. For ε ≤ 2 and T ≤ 10 the inequality does hold numerically, and Θ(1/√T) at fixed ε remains plausible.

**Part 2 is a calculation about particular schemes.** It treats exact unbiased deconvolution with checkpoints. It does not cover "any tree-based continual counter", biased estimators, or joint use of nodes. The Θ also hides a factor of about 4^d that matters when d grows.

**Part 4 is correct as stated.** The mechanism is DP only within {x(b), x'(b)}; a single-event neighbour usually leaves the family. It is evidence, not progress on A_1.

**Unsupported claim.** The Khintchine bound M* ≥ √(π/8)·√m/ε has no proof in the document and no test.

## verify.py

It needs numpy and scipy, which the system Python here lacks. In a clean environment it exits 0 and all printed numbers match Section 6. The sensitivity tests (1, 2, 4) and the deconvolution test (5) are sound. Problems:

- **Test 3 undercuts the claims about Algorithm C.** C is worse than A in every row and worse than B in every row. On sparse streams at T = 1024 its error is 1531, larger than T itself.

  | Sparse stream, T | Alg A | Alg B | Alg C |
  |---|---|---|---|
  | 1024 | 61.6 | 241.2 | 1531.4 |
  | 4096 | 138.8 | 529.3 | 1271.5 |
  | 16384 | 217.5 | 827.7 | 1975.3 |

- **The adaptivity is never exercised.** The threshold τ_0 is about 6,400 to 9,600 for these T, while at most about 25 items are ever heavy. C stays at w = 1 on *both* stream types, so "locked at w = 1" is not evidence of good selection. By my estimate C overtakes A only around T ≈ 2^26 to 2^28.
- **Test 3 asserts nothing** and prints PASS unconditionally.
- **Code and theorem differ:** the SVT margin is 1.5 × 6/ε_svt in code and 2 × 8/ε_svt in the proof.
- **Section 1 claims parity LPs for ε ∈ {0.5, 1, 2}**; the script runs ε = 1 only. Section 4 claims 1-item LPs for T = 1..5; the script runs T = 1..4, with multiplicity capped at 2.
- **Test 4** exercises only the high-activity branch on 0/1 multiplicities. The low branch and the K-phase extension are untested.

My own check of the Phase-2 identity with arbitrary signed multiplicities found 0 violations in 3,000 instances, and at most 1 changed entry.

## Novelty

| Claim | Prior work | Assessment |
|---|---|---|
| 1A, approx. DP | JKRSS'23 Thm 1.5 and 3.10 (from Jain et al., ICML'23) | Known |
| 1A, pure DP √(T/ε) | HSS'24 Thm 1 gives √(K/ε), K ≤ T; JKRSS'23 Thm 1.7 gives the matching lower bound | Known. The "Before: T^{1/2} / After: √(T/ε)" row is wrong |
| 1B | JKRSS'23 Alg. 1: ignores items after flippancy exceeds w, opens up the tree | Known |
| 1C, algorithm | JKRSS'23 Alg. 3: dyadic copies of Alg. 1, SVT on the number of items with flippancy ≥ w against √w/ρ | **Known** |
| 1C, tail-flippancy bound | Implicit in JKRSS'23 Cor. 3.8 (error O(ℓ + √w·polylog) when ℓ items exceed w) | Modest; I did not find it stated |
| 2 | JKRSS'23 Thm 1.7 | Known (the paper says so) |
| Upper-bound barrier | HSS'24 Thm 7: every *output-determined* event-level algorithm inherits the item-level bound | Prior result is much stronger than Theorem 2's corollary, and **uncited** |
| 3, two-phase barrier | Not found | **Appears new**; short but clean |
| 4, reductions | Not found | Appears new once repaired |
| 5 | Not found | Appears new, but partial |

**Is the gap still open?** As far as I can find, yes. Aamand–Chen–Silwal (Feb 2026) call closing T^{1/4} vs T^{1/3} "a challenging open problem" and avoid it with multiplicative error. Raskhodnikova–Steiner (June 2026 version) also describe it as open. Cummings et al. (2025) improve space, not the exponent. Andersson–Jain–Sivakumar (Jan 2026) improve accuracy through matrix factorization and should be cited beside 1B. I searched arXiv listings and the web; an unindexed result could have been missed.

## Required changes

1. Credit JKRSS'23 Alg. 1 and Alg. 3 for 1B and 1C. Claim only the instance-wise analysis, and add the K^{1/3} corollary.
2. Cite and compare with HSS'24, especially Theorem 7.
3. Replace the proof of Theorem 4 with the released-activation-time argument.
4. Restrict Theorem 3's summary to Phase-2 outputs and oblivious Phase 2. Fix the K-phase proof.
5. Restrict 5(3) to Tε = O(1), or prove the fixed-ε case. Drop "ruled out" and "100% rigorous".
6. Relabel 5(2) as a remark. Prove or remove the Khintchine bound.
7. Report Test 3 honestly, and make the LP claims match the script.
8. Fix the Θ(T) example and the pure-DP table row.

## Sources

- [Jain, Kalemaj, Raskhodnikova, Sivakumar, Smith, NeurIPS 2023](https://arxiv.org/abs/2306.06723)
- [Henzinger, Sricharan, Steiner, APPROX/RANDOM 2024](https://arxiv.org/abs/2408.11637)
- [Cummings, Epasto, Mao, Mukherjee, Ou, Zhong, 2025](https://arxiv.org/abs/2505.23682)
- [Raskhodnikova, Steiner, fully dynamic graphs](https://arxiv.org/abs/2409.17623)
- [Aryanfard, Henzinger, Saulpic, Sricharan, 2025](https://arxiv.org/abs/2512.15981)
- [Andersson, Jain, Sivakumar, 2026](https://arxiv.org/abs/2601.02257)
- [Aamand, Chen, Silwal, 2026](https://arxiv.org/abs/2602.10360)
