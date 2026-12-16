# Referee Report: Batch-2 DP Open Problem #30 (Adaptive Unlearning vs. DP)

**Verdict: MAJOR REVISION** (a reject at STOC/FOCS/COLT in its present form). Audited 2026-12-16. `SOLUTION.md` (sha256 `a290f566…`) and `verify.py` (`6e204a78…`) were not modified.

## 1. Bottom line

Two results have a sound core: the storage lower bound (Theorem 3) and the convex joint-DP lower bound (Theorem 4a). Both have proof errors that I can repair. The rest cannot carry the claim "Resolved with a Complete Sharp Dichotomy":

1. **The headline upper bound is trivial and largely known.** Retraining with one deterministic SGD pass is (0,0)-exact, costs `O(n)` gradients and matches the APCO rate. Gupta et al., whom the document cites, already state that deterministic and fresh-noise methods are adaptively robust. Regehr–Kamath–Lowy already prove the Theorem 2 strongly convex rate.
2. **Several claims are false as stated.** These are the non-convex lower bound (5b.1), the sublinear time of the adaptive non-convex algorithm (5a), the `gamma`-dependent lower bound (4a.2) and the stated DISA rate (1b). The construction in 5b.2 does not work.
3. **The formal definition rules out the document's own baselines.** Under Section 2.3, Definition 1, zero-update unlearning (Theorem 4b) is impossible.
4. **The "matching bounds" are not there.** There is no lower bound on unlearning time anywhere, and no storage upper bound matches Theorem 3.

| Item | As written | After repair |
|---|---|---|
| Thm 1(a) privacy | Correct | Not new; dominated by retraining |
| Thm 1(a) risk, general convex | Correct | Same rate as one-pass retraining |
| Thm 1(a) risk, strongly convex | Proof gives an extra `beta/gamma` on the `m^2/n^2` term | State it |
| Thm 1(b) DISA, general convex | **Correct** | Best upper bound in the paper |
| Thm 1(b) DISA, strongly convex | **False as stated** (missing bias term) | One extra term; `K = sqrt(n)` survives |
| Thm 2 residual (2) | **Correct** | - |
| Thm 2 strongly convex | Hypotheses are contradictory | Easy fix; rate already published |
| Thm 2 general convex | Rate correct | No storage saving at constant `eps` |
| **Thm 3** | Invalid information-theoretic step | **One-line fix, theorem survives** |
| **Thm 4(a)**, general convex | Two gaps in the proof | **Survives with other constants** |
| Thm 4(a), strongly convex | **False for `gamma < 1`**; `delta` condition missing | Needs a different instance |
| Thm 4(b) | Inconsistent with Definition 1; reduction incomplete | Needs new definition and argument |
| Thm 5(a) exactness, oblivious rate | Correct | - |
| Thm 5(a) data-aware rate | Right up to rounding and constants | Easy |
| Thm 5(a) data-aware time | **False** | Partial repair only |
| Thm 5(b).1 | **False as stated** | Replace `n^{-1/3}` by `n^{-1/2}` |
| Thm 5(b).2 | **Construction fails** | Plausible with a rescaled penalty |

## 2. P0 findings (block acceptance)

### P0-1. The headline is either trivial or contradicted by the document's own table

**Retraining already gives the answer.** The verdict section asks whether unrestricted adaptive unlearning needs `sqrt(md)/n`. It puts no limit on time, so retraining settles it. Take one deterministic pass of projected SGD over `S_t` in ID order with a fixed step `eta <= 2/beta`:

- It is (0,0)-exact, strong and fully adaptive, because it is a deterministic function of `S_t`.
- It costs `|S_t|` gradients with no logs and no noise.
- Each update is non-expansive, so deleting or appending `m` records moves every iterate by at most `m*eta*L`.
- The excess risk is therefore at most of order `D^2/(eta n) + (m+1) eta L^2`, which is `LD sqrt((m+1)/n)`. That is the APCO rate.

APCO needs `O~(n)` time per update and only gets `(eps, delta)`. In general convex SCO it is dominated in every column of the table.

**The fully adaptive claim is not supported.** The verdict says unlearning "strictly beats" `sqrt(md)/n` "against a fully adaptive adversary across every standard resource regime". In the data-aware column:

- APCO has `sqrt((m+1)/n)`.
- The DP row has `1/sqrt(n) + sqrt(md)/(eps n) + m/n`.
- APCO beats `sqrt(md)/(eps n)` only when `d >> eps^2 n`, not "for all `md >> eps^2 n`".

| n | m | d | md/n | APCO | DP row | Better |
|---|---|---|---|---|---|---|
| 1e6 | 1e3 | 1e4 | 10 | 3.2e-2 | 5.2e-3 | DP |
| 1e6 | 1e3 | 1e5 | 100 | 3.2e-2 | 1.2e-2 | DP |
| 1e8 | 1e4 | 1e6 | 100 | 1.0e-2 | 1.2e-3 | DP |

The DP row's `+m/n` is also asserted without proof. If it is wrong, the comparison is undefined; if it is right, the headline is false.

**"Matching lower bounds" is unsupported.**
- *Time:* no lower bound appears.
- *Storage:* at `alpha = 1/sqrt(n)` the lower bound is `d sqrt(n)`. The upper bounds offered are `nd` words, or `d^2` words at a worse risk.
- *Data-aware risk:* only an `Omega(m/n)` remark, against an upper bound of `sqrt(m/n)`.

**Fix.** Restate the question with a resource constraint. Lead with DISA, Theorem 3 and Theorem 4(a). Drop "Resolved", "Complete" and "Sharp".

### P0-2. Core novelty claims are in papers the document cites

**Adaptivity with "zero composition" (Theorems 1a and 2).** Gupta et al. (`2106.04378`, Section 1.2) write:

> "Deterministic methods and methods that depend only on randomness that is sampled after the deletion request are already robust to adaptive deletion. This includes techniques that find an approximately optimal solution to a strongly convex problem and then perturb the solution … e.g. Guo et al. [2019], Neel et al. [2021], Sekhari et al. [2021]."

This is the whole privacy argument of Theorems 1(a), 1(b) and 2. The table in Section 1 says the opposite:

| Paper | Document says | Paper says |
|---|---|---|
| Guo et al. | "Non-adaptive" | Listed by Gupta et al. as adaptively robust |
| Neel et al. | "Focused on oblivious sequences" | Remark after Def. 2.8: the basic algorithms "have guarantees also for adaptively chosen update sequences" |
| Sekhari et al. | "no adaptive guarantees" | Listed by Gupta et al. as adaptively robust |
| Suriyakumar–Wilson | "Empirical/online ERM focus" | Handles "online delete requests selected in an adaptively adversarial manner", with generalization guarantees |

**APCO is Descent-to-Delete.** Neel et al., Algorithms 1–3, warm-start gradient descent and publish with fresh Gaussian noise. APCO changes the optimizer to an accelerated one. Their Section 4 also partitions the data, solves per shard and averages using Zhang–Duchi–Wainwright with `K <= sqrt(n)`. DISA replaces the random partition by a deterministic one. That change is useful, but the lineage must be stated.

**Theorem 2, strongly convex, is published.** Regehr–Kamath–Lowy (`2606.01527`), Theorem 8, proves for Sekhari's Newton step

`kappa (L^2/mu)(1/n + (m/n)^2) + beta (M L^2/mu^3)^2 d m^4 log(1/delta)/(eps^2 n^4)`.

This is Theorem 2's bound, obtained from the same smoothness argument. It was already in v1 (2 June 2026). Their Theorem 5 also proves the data-aware retraining rate `1/n + (m/n)^2` of Theorem 1(a). The document cites this paper and mentions neither result.

**Terminology is misattributed.** In Neel et al., "strong/weak" refers to how runtime grows with sequence length. State-level secrecy is their "perfect" unlearning. The "joint-transcript DP + conditional unlearning" definition is not in Gupta et al.; present it as the author's own.

### P0-3. Theorem 5(b).1 is false: there is no `Omega(n^{-1/3})` statistical term

The theorem claims `Omega(n^{-1/3} + ...)` for DP, joint-DP and zero-update unlearning, saying it follows "immediately" from embedding quadratics.

- **The embedding cannot give it.** Quadratics are convex. Arora et al. (`2206.00846`) show the optimal DP stationarity rate for convex losses is `1/sqrt(n) + sqrt(d)/(eps n)`.
- **The bound is false for fixed `d`.** Gradient flow shows an `alpha`-stationary point exists within distance `Delta/alpha` of 0. Run the exponential mechanism on a net of that ball with score `-||grad F_S||`, whose sensitivity is `O(L/n)`. Uniform convergence of gradients then gives `O~(sqrt(d/n) + d/(eps n))`. For fixed `d` this is `O~(n^{-1/2})`, far below `n^{-1/3}`.
- **The joint version is false too.** Take `m = 1` and run this mechanism afresh at each step with half the budget. Both hypotheses hold with `eps_u = 0`.

The `n^{-1/3}` bound of Arjevani et al. is an oracle-complexity bound. It does not limit algorithms that hold all `n` samples.

The "Tight Equiv." entry is also unsupported. The upper bound in Arora et al. is `n^{-1/3} + (sqrt(d)/(eps n))^{1/2}`, which does not match `sqrt(d)/(eps n)`.

**Fix.** Use `Omega(n^{-1/2} + min(1, sqrt(md)/(eps n)))`, or state an oracle model with high `d`. Remove "Tight Equiv."

### P0-4. Theorem 5(b).2: the gate never opens

The proof adds `||theta_1||^2/4` to every selector and claims the stationary point has `<u_{r*}, theta_1> >= 3/4`. Under `D'_{r*}` there are `2T-1` selectors, so the penalties sum to `(2T-1)/4 * ||theta_1||^2`. The stationary point is `theta_1 = 2u_{r*}/(2T-1)`, where `<u_{r*}, theta_1> = 2/(2T-1)`, about `1/T`. All gates are then closed, so **every `theta_2` is exactly stationary** and the output carries no information about `v_{r*}`.

Numerically, with `k = 64` and `T = 25`:

| theta_2 | `<u, theta_1>` | `norm(grad F)` | `<v, theta_2>` |
|---|---|---|---|
| 0 | 0.041 | 1.5e-18 | 0 |
| `-v` | 0.041 | 1.5e-18 | -1 |

`verify.py` misses this because it sets `th1 = U[r_star]` by hand and never tests stationarity in `theta_1`.

**Possible fix.** Use a per-selector penalty `||theta_1||^2 / (2(2T-1))`, which moves the target to `u_{r*}`. Then prove that no approximate stationary point has `<u_{r*}, theta_1>` near 1/4. The "(or projected FOSP)" alternative has no proof.

### P0-5. Theorem 5(a): the claimed worst-case time `O~(n/K)` is false for the data-aware algorithm

The algorithm evaluates the gradient of all `R` candidates on a validation half of size `N/2`, where `N = n/K`. The prescribed failure probability forces `R = Theta~(1 + m/K)`. The cost is `R*N/2 = Theta~((n/K)(1 + m/K))`, which exceeds a **full retrain** once `m >> K^2`.

| n | K | m | R | Validation gradients | Claimed `n/K` | Multiple of full retraining |
|---|---|---|---|---|---|---|
| 1e6 | 10 | 1e5 | 46,903 | 2.3e9 | 1e5 | 2345x |
| 1e6 | 30 | 1e5 | 15,638 | 2.6e8 | 3.3e4 | 261x |
| 1e6 | 100 | 1e4 | 818 | 4.1e6 | 1e4 | 4.1x |
| 1e6 | 100 | 1e2 | 28 | 1.4e5 | 1e4 | 0.14x |

**Fix.** State `O~((n/K)(1 + m/K))`, and claim sublinearity only for `m << K^2`. Validating on about `R^{1/3} N^{2/3}` points keeps the rate and gives `O~(N)` time when `R <= N^{1/4}`. I see no repair covering all `m`.

### P0-6. Definition 1 makes zero-update unlearning impossible

Definition 1 conditions on the whole history `tau_{<t}`, including `theta_{t-1}`. With zero updates `theta_t = theta_{t-1}`, so the conditional law is a point mass. That cannot be `(eps, delta)`-close to a non-degenerate `A(S_t)`. Hence:

- Theorem 4(b)'s "equivalent to an `m`-adjacent DP mechanism" is false under the document's definition.
- The `Theta(.)` table entry for zero-update unlearning has no valid upper bound.
- DP no longer implies unlearning, although the comparison depends on that implication.

Gupta et al. condition on the update sequence only, and their guarantee is one-sided.

**Fix.** Define marginal and conditional unlearning separately, and say which one each theorem uses.

## 3. P1 findings (must fix)

**P1-1. Theorem 3 uses a false identity.** Step 4 writes `I(M_0; w_r) = I(M_0, U_r; w_r)` because `U_r` is independent of `w`. Independence gives only `I(M_0, U_r; w_r) = I(M_0; w_r | U_r) >= I(M_0; w_r)`, which is the wrong direction. With `M = w XOR U`, the two sides are 0 and 1 bit.

*Repair (complete).* Let `Y` be the types of all `n` records: the index `r` and payload/sel+/sel- label, without `v`. `Y` is independent of `w_{1:T}`, and `U_r` is a function of `Y`. Then
`B >= H(M_0 | Y) >= I(M_0; w_{1:T} | Y) >= sum_r I(M_0; w_r | Y) = sum_r I(M_0, Y; w_r) >= sum_r I(theta_hat_2^{(r)}; w_r)`.
The rest of the proof stands and the constants do not change.

**P1-2. Theorem 3's "separation from DP" compares different tasks.** The DP learner protects one record; the unlearner handles `m = 3000 sqrt(n)` deletions. Any learner that outputs a model stores `O(d log n)` bits, private or not. The true separation is between learning and unlearning. Also state that it needs `n >= 1.44e8`, from `m <= n/4`.

**P1-3. Theorem 3 omits the closest prior work.** Cherapanamjeri et al., *The Space Complexity of Learning-Unlearning Algorithms* (COLT 2025, `2506.13048`), prove unlearning storage lower bounds, including `Omega(n)` bits at constant VC dimension and bounds for a limited number of deletions. Radić–Singhal–Sanyal, *Why Forget-Only Unlearning Needs Memorization* (`2610.10519`, October 2026), lower-bound `I(M;S)` by summing over deletion requests, which is the strategy of Step 4. Neither covers excess risk in smooth SCO, so a contribution remains. It must be positioned against both.

**P1-4. Theorem 2, general convex, saves no storage.** It beats `sqrt(md)/(eps n)` only for `d >> eps^2 n^{6/5} m^{1/5}`. For constant `eps` this forces `d >> n`, so the `d^2` Hessian is larger than the raw `nd` dataset. At `n = 1e6`, `m = 1e3`, `eps = 1`, the threshold is `d = 6.3e7`, or `63n`. Having `d < n` requires `eps < (nm)^{-1/10}`. The verdict's claim of beating the rate "even with zero raw-data storage (`O(d^2)` space)" has to go, or be restricted to the strongly convex case.

**P1-5. Theorem 2, strongly convex, has contradictory hypotheses.** No function on all of `R^d` is both `L`-Lipschitz and `gamma`-strongly convex. Work on a bounded domain with an interior minimizer, as Regehr et al. do, and handle noise that leaves the domain.

**P1-6. Theorem 4(a), strongly convex, is false for `gamma < 1`.** The instance `(gamma/2)||theta - z||^2` scales linearly in `gamma`, so (6) yields `gamma*md/(eps^2 n^2)`, not `md/(gamma eps^2 n^2)`. The `1/(gamma n)` term fails too. The Gaussian mechanism (`n = 1e4`, `d = 400`, `m = 1`, `eps = 1`) violates the claim:

| gamma | Achieved excess | Claimed `1/(gamma n)` | Claimed `md/(gamma eps^2 n^2)` |
|---|---|---|---|
| 0.1 | 3.9e-5 | 1.0e-3 | 4.0e-5 |
| 0.01 | 3.9e-6 | 1.0e-2 | 4.0e-4 |

*Repair.* Use `(gamma/2)||theta||^2 - <theta, z>` with subsampling rate `eta = gamma`. The fingerprinting step then gives the claimed privacy term.

**P1-7. Theorem 4(a), strongly convex, is missing a `delta` condition.** Step 5 assumes `delta~ <= alpha^2/(16d)`. The hypothesis is only `delta~ <= 1e-4/d`, and here `alpha^2` can be as small as `md/(eps^2 n^2)`. Add `delta~ <= c*m/(eps~^2 n^2)`.

**P1-8. Theorem 4(a), Step 4, confuses conditional and unconditional error.** The bound uses `E||M_t - p||^2` where the proof needs it conditioned on `B_i = 1`. If the error correlates with the number of active records, the sum over `i` can exceed `eta*n*alpha^2*d`. In a toy example with `eta*n = 2` the ratio is 3.2. *Repair:* Cauchy–Schwarz on `sum_i B_i`, using `||M - p||^2 <= 4d`, replaces `alpha^2` by `O(alpha)`. The general convex rate survives with a smaller constant. At `eta = 1` there is no problem.

**P1-9. The Theorem 4(a) barrier comes from conditioning on past outputs.** Conditional unlearning with `eps_u = 0` forces `theta_1, ..., theta_m` to be independent fresh draws, so the result is a composition lower bound for `m` independent mechanisms. It does not show that joint DP plus unlearning costs `sqrt(m)`. For the same linear loss and an oblivious sequence:

- Release suffix sums through a binary tree over the `m` deleted positions, and pad every release to exactly `h = log2(m) + 1` noise terms.
- Let `A(S)` add fresh noise of the same variance. Then each `theta_t` has **exactly** the marginal law of `A(S_t)`.
- The transcript is jointly DP, with per-coordinate variance proportional to `h^2` instead of `m`. At `m = 2^20` this is 441 against about 1e6.
- The risk is `sqrt(d)*polylog(m)/(eps n)`.

So the `sqrt(m)` disappears under marginal unlearning, which is the natural reading for oblivious sequences. The theorem is still correct for the conditional definition. Section 9 should say this, and "the exact two structural barriers" must be withdrawn.

Kuang–Xia, *Minimax Gaussian Mechanisms for Continual Machine Unlearning* (`2610.11628`, October 2026), must be cited. They study adaptive deletions, one Newton step from the original fit, and fresh versus correlated Gaussian noise. They find that fresh noise costs a factor of order `M` in variance for transcript certification.

**P1-10. Theorem 1(b), strongly convex, omits a bias term.** The proof's remainder includes `beta^2 L^2/(gamma^4 N^2)`, which the statement drops. With `M = 0` the theorem claims `O(1/n)` for every `K <= n/2`. Counterexample: `f = a(theta - b)^2/2` with `(a,b) = (1,1)` or `(3,-1)`, each with probability 1/2.

| n | K | n x risk |
|---|---|---|
| 256 | 32 | 1.4 |
| 1024 | 128 | 3.4 |
| 4096 | 512 | 13.1 |
| 4096 | 64 (= sqrt n) | 0.78 |

Add `beta^3 L^2 K^2/(gamma^4 n^2)`. The `K = sqrt(n)` claim survives. Also, the cited ZDW Theorem 1 carries a `log d` factor. Either prove a dimension-free version or drop "completely eliminating the dimension dependence".

**P1-11. Theorem 4(b)'s reduction does not cover population risk.** Feeding `m` copies of each of `n/m` records gives data that is not i.i.d., so the learner's SCO guarantee says nothing about it. Use a resampling reduction or block-level fingerprinting, and track `delta`.

**P1-12. DISA's "bit-for-bit" strong exactness needs care.**
- Adding `(new - old)/K` to a floating-point average differed from a fresh average in 993 of 1000 updates. Recompute the sum.
- Katyusha and SVRG are randomized. Fix the seed and cold-start each shard.
- The "next ID" counter reveals that a later-deleted record was once inserted, so it is not a function of `S_t`. Exclude it from the state or define `S` to carry it.

**P1-13. Theorem 5(a), item 2, is not proved for model-adaptive adversaries.** The remark in Section 2.2 needs a permutation-invariant algorithm, and max-shard selection is not one. Each deletion from the active shard exposes another shard's model. After about `K` deletions the adversary has seen all shards and can make any chosen one active. The expectation bound must then cover the worst of `K` shards. Restrict item 2 to oblivious adversaries or use the boosted bound.

## 4. P2 findings

1. **Pigeonhole rounding (5a).** "At most `floor(m/K)` lost" fails when `K` does not divide `n`. For `n = 41`, `K = 4`, `m = 5`, the active shard can lose 2, not 1. With `m = 1` it loses 1, not 0, so the union bound covers no corrupted set. Use `floor(m/K) + 1`. `verify.py` tests only `n = 1000`, `K = 20`.
2. **Pinelis constant (5a).** With `N/2` validation points the stated threshold gives `2(gamma/4R)^{1/2}`, not `gamma/(2R)`. Enlarge it by `sqrt(2)`.
3. **Quantifiers (5a.3).** SPIDER uses fresh randomness, so the bound holds per adversary over data and randomness, not "over `S_0`, simultaneously for all sequences".
4. **Constant in Theorem 3.** `T >= 2n/(3m)` fails for some ratios: at `n/m = 5` and maximal `alpha`, `T = 3 < 3.33`. The tail bound still holds (exact tail 4.9e-4 at `n = 150`, `m = 30`). Assume `alpha <= m/(4000n)`. Also, `T <= n` does not follow from an upper bound on `alpha`; cite the `Omega(1/sqrt(n))` statistical bound.
5. **Triangle composition (4a).** The correct `delta~` is `e^{eps_c} delta_DP + (1 + e^{eps_c + eps_DP}) delta_c`. The stated coefficients 1 and 2 are too small.
6. **KOV citation.** Theorem 2.4 of KOV is the data-processing inequality. The post-processing direction used here is Theorem 2.5 (Blackwell).
7. **"Exact tight" in 4(a).** The upper bound has an extra `sqrt(log(1/delta))`. Say "tight up to logs".
8. **Strongly convex rate in 1(a).** The statement drops the `beta/gamma` on `m^2/n^2` that its proof produces.
9. **Unproved table entries.** The data-aware entries for strongly convex DISA and for Theorem 2 have no proof. The DISA one is easy: good shards move the average by `O(m/n)`, and depleted shards contribute `O(mD/n)`.
10. **Hybrid Newton time.** Forming the Hessian at each reset costs about `nd^2` arithmetic. The amortized bound counts only gradients.
11. **Parameters fixed in advance.** `sigma`, `Lambda`, `lambda` and `m` must be constants, not recomputed from `|S_t|`, or `A(S_t)` has a different noise variance. The data-aware rates need `m` known at training time, so "arbitrarily long sequences" applies to privacy only.
12. **Units of `tau`.** Theorem 1(a) gives two different formulas joined by "or". Give one.
13. **References.** There is no bibliography. SISA, ZDW, SPIDER, Pinelis, KOV and DRV are cited by name only.

## 5. What I re-derived and could not break

- **Theorem 1(a):** the Gaussian privacy step, and the deterministic stability bound (1).
- **Theorem 1(b):** the good/depleted shard argument for data-aware adversaries, for every `K <= n/2`.
- **Theorem 2:** the Taylor residual (2), the self-bounding step, the choice of `lambda` and the exponent 1/7.
- **Theorem 3:** `phi` is convex and C^2, with `phi'' <= 6` and `|phi'''| <= 96`. The conditional i.i.d. claim, the risk gap, the Markov step, the cap count and the entropy bound all hold.
- **Theorem 4(a):** the Hellinger affinity formula, inequality (4), tensorization, the fingerprinting identity and (5), and the Cauchy–Schwarz step with its factor 2. The deletion order is handled correctly.
- **Theorem 5(a):** exactness and the oblivious rate.

## 6. `verify.py`

It runs in 4 seconds and exits 0. It establishes much less than its docstring claims.

| Module | What it does not test |
|---|---|
| 1 (APCO) | Solver error is 3e-16 against `tau = 1e-7`, so the privacy check is `0 <= 1e-5`. No risk rate. |
| 2 (DISA) | Compares the same solver on the same shards. "Exact" means `< 1e-11`. One value of `K`; misses P1-10. |
| 3 (Newton) | Residual is 0.07% of the bound. No general convex rate and no storage comparison. |
| 4 (Storage) | Geometry only. The information step, where the error is, is untested. |
| 5 (Joint DP) | Formula and identity only. Inequality (6) and the `gamma` scaling are untested. |
| 6 (Non-convex) | No SPIDER, boosting or timing. `K` divides `n`. `theta_1` is set by hand, which hides P0-4. |

## 7. Literature audit (through December 2026)

All 15 arXiv IDs in the Section 1 table resolve to the stated titles and authors. Regehr–Kamath–Lowy is real. It was first posted on 1 June 2026 as "Near-Optimal **Pure** Machine Unlearning…" and retitled in v2 (17 September 2026). The quoted rate is correct. I confirmed that Huang–Canonne has a JPC article page, but not its volume or year. I did not independently check every other venue label. The errors are in how results are described; see P0-2.

**Must add:**

| Paper | Why |
|---|---|
| Cherapanamjeri et al., COLT 2025, `2506.13048` | Unlearning storage lower bounds |
| Radić–Singhal–Sanyal, Oct 2026, `2610.10519` | Information lower bounds without retained data |
| Kuang–Xia, Oct 2026, `2610.11628` | Adaptive data-free Newton; fresh vs. correlated noise |
| Allouah et al., ICLR 2025, `2412.09119` | Utility/time/space trade-offs and separation from DP |
| Van Waerebeke et al., ICML 2025, `2502.17323` | First minimax bounds on unlearning time |
| Bourtoule et al. (SISA); Zhang–Duchi–Wainwright, `1209.4129` | Direct ancestors of DISA |

**Should add:** `2611.03445` (error accumulation in sequential second-order unlearning, pointwise vs. pathwise certification), `2607.20192` (complexity of second-order certified unlearning), `2602.14938` (variance-reduced unlearning), `2603.03172` (retain sensitivity), `2602.16697` (perfect retraining can leak undeleted data), `2404.01712` (Hessian-free online unlearning, ICLR 2025), `2505.08557` (online learning and unlearning), `2312.10336` (minimax unlearning).

I found no prior paper with Theorem 3's `d/alpha` bound for smooth SCO, or with Theorem 4(a) as a formal statement. That is absence from my searches, not proof of novelty. For the papers in the "should add" list I read abstracts or opening pages only.

## 8. Prioritized fix list

**P0**
1. Rewrite the verdict, title and summary table around resource-constrained unlearning. Add the retraining baseline and correct the data-aware column.
2. Credit Gupta, Neel, Suriyakumar–Wilson and Regehr et al. (Theorems 5 and 8). Correct the literature table. Present APCO and strongly convex Theorem 2 as known.
3. Replace `n^{-1/3}` in Theorem 5(b).1, and wherever it recurs as a lower bound (Theorem 4b and the table).
4. Repair or delete Theorem 5(b).2.
5. Correct the running time in Theorem 5(a).
6. Separate marginal from conditional unlearning, and fix Theorem 4(b).

**P1**

7. Insert the conditioning repair in Theorem 3, and position it against the two storage papers.
8. Repair Theorem 4(a): new strongly convex instance, `delta` condition, and the conditional-error step.
9. State the tree-mechanism limitation and narrow the "structural barrier" claim.
10. Add the DISA bias term, and fix the exactness details.
11. Fix Theorem 2's hypotheses and withdraw the general convex storage claim.
12. Prove or remove the model-adaptive claim in 5(a) and the SCO reduction in 4(b).

**P2**

13. Apply the items in Section 4, and extend `verify.py` to cover the failures above.

**Suggested repositioning.** A defensible paper would contain:
- DISA as a (0,0)-exact, adaptively robust scheme with sublinear updates.
- The repaired `Omega(e^{-eps} d/alpha)` storage bound.
- The repaired convex joint-DP bound, stated together with the tree-mechanism escape.

Regehr et al. ask whether the optimal strongly convex rate is achievable without a full pass over the data. Strongly convex DISA with `K = sqrt(n)` looks like a partial answer for Hessian-Lipschitz losses, `eps` at most about `d`, and `m << sqrt(n)`. In that range `(m/n)^2` is below `1/n`, so the gain is in time, not in the statistical rate. It is worth stating carefully.
