# Round-2 Referee Report: Batch-2 DP Open Problem #30 (Adaptive Unlearning vs. DP)

**Verdict: MINOR REVISION.** No P0 remains. Eight P1 items and eleven P2 items do. Audited 2026-12-16.

I read all of the revised `SOLUTION.md`, re-derived the repaired proofs, ran `verify.py`, wrote independent checks, and compared the key citations with the arXiv papers. None of the four input files was modified (hashes in Section 8).

## 1. Bottom line

The revision is substantial and mostly honest. The three central lower-bound arguments now hold:

- **Theorem 3 (storage):** correct, constants included. I could not break it.
- **Theorem 4(a) (joint DP plus conditional unlearning):** both lower bounds are correct. The unconditional redraw in Step 4 is better than the repair I proposed, because it keeps `alpha^2` and not `alpha`.
- **Theorem 5(b) (stationarity):** correct.

I do not accept the paper yet. `REVISION_NOTES.md` says every Round-1 item is "addressed in full", and that is not so. The revision also introduced new errors:

- **False as stated:** the claim that DP implies Definition 1, the strongly convex DISA rate at `d = 1`, the DISA and max-shard running times under adversarial insertions, and the strongly convex comparisons with DP.
- **False proof step:** one step in Theorem 4(b).2.
- **Unsupported by its proof:** the headline `O~(n/K)` time for general convex DISA.
- **Invented titles:** two bibliography entries.

Each has a short local repair, given below. None changes a main rate, which is why this is not a major revision.

## 2. Remaining P1 findings (must fix before acceptance)

### R2-P1-1. Definition 1 still excludes zero-update unlearning (P0-6 only partly fixed)

`SOLUTION.md:121-124` quantifies marginal unlearning over **every data-aware adaptive adversary**. It then says "`m`-adjacent `(eps, delta)`-DP implies marginal zero-update unlearning for `m` deletions". That is false.

**Counterexample.** Let `A(S) = N(mean(S), sigma^2)`. The adversary deletes record 1 if `theta_0` is above its median and record 2 otherwise. Consider the event "record 1 was deleted and `theta_1` is below the median".

- With zero updates, `theta_1 = theta_0`, so the event has probability 0.
- With a fresh draw from `A(S_1)`, it has probability about 1/4.

So `delta` must be about 1/4 or more, however large `sigma` is. The same argument rules out every non-degenerate zero-update learner, which is the Round-1 P0-6 failure again. Gupta et al. need max-information for exactly this reason.

**What survives.** Theorem 4(b) is stated for oblivious deletions, so its content is unaffected.

**Fix.** Split Definition 1 into 1-obl (fixed update sequence) and 1-adp (adaptive). State the DP implication, Theorem 4(b), Proposition 4.1 and the zero-update table row under 1-obl only. Also drop "at least as strong" when comparing with Gupta et al.: their Definition 2.3 conditions on `u_{<=t}` with a failure probability `gamma`, so the parameters do not transfer one-for-one.

### R2-P1-2. General convex DISA: the proof does not give `O~(n/K)` time against a data-aware adversary

Theorem 1(b).2 (`SOLUTION.md:235`, proof at line 254) offers two solvers. In general convex SCO, `lambda = (L/D) sqrt(K/n)`, so the shard condition number is of order `sqrt(n/K)`, not a constant.

- **Deterministic accelerated PGD** costs `(n/K) sqrt(kappa)`, which is about `(n/K)^{5/4}`. This is sublinear only for `K >> n^{1/5}`, not "for every `1 << K`".

| n | K | Cost divided by one-pass retraining | Claimed |
|---|---|---|---|
| 1e6 | 10 | 1.78 | 0.10 |
| 1e6 | 64 | 0.17 | 0.016 |
| 1e9 | 10 | 10.0 | 0.10 |

- **Fixed public seed SVRG/Katyusha** has the right cost, but its accuracy guarantee averages over the seed. A data-aware adversary can choose `S_m` after seeing the public seed, so that guarantee no longer applies. My Round-1 advice in P1-12 ("fix the seed") fixed exactness and missed this.

The same slip affects **APCO**: the table says `O~(n)` in general convex SCO, but Theorem 1(a) gives `n sqrt(beta_eff/lambda)`, about `n^{5/4}` for the oblivious choice of `lambda`. My Round-1 report repeated that error.

**Fix (complete).** In general convex SCO, replace the shard ERM by the document's own Section 4.1 baseline: **one deterministic pass of projected SGD on each shard**. It uses exactly `|B_k|` gradients and no seed.

- A good shard satisfies `risk_k <= O(D^2 K/(eta n) + eta L^2 + m_k eta L^2)`. Depleted shards contribute `O(mLD/n)` as before.
- Averaging with `eta = min(2/beta, (D/L) sqrt(K/(n(1 + m/K))))` gives `O(LD sqrt((K+m)/n) + beta D^2 K/n)`.

In simulation (`n` up to 16000, `K` in {4, 16, 64}, `m` up to `n/10` adversarial deletions) its risk stayed below `LD sqrt((K+m)/n)` every time. Strongly convex DISA is unaffected, since `kappa` is constant there.

### R2-P1-3. Adversarial record IDs break the stated running times (new in this revision)

Removing the server-side counter means that insertion requests carry their own IDs (`SOLUTION.md:89`). The adversary chooses the requests, so it can choose every inserted ID congruent to 1 mod `K`. One shard then has `n/K + m` records. At `n = 1e6`, `K = 1000`, `m = n/2`, that is 501 times the claimed size, and the update time is linear in `n`.

- **Theorem 1(b).2** claims `O~(n/K)` without a condition. Only the proof mentions "bounded per-shard load, or sequential IDs".
- **Theorem 5(a).1** claims "worst-case" `O~(n/K)`. Max-shard selection then picks the overloaded shard.

**Fix.** Put the load condition in both theorem statements: either every shard receives `O(n/K)` insertions, or IDs are sequential and assigned outside the adversary's control. Deletion-only claims are fine.

### R2-P1-4. Theorem 4(b).2 contains a false step

The case `gamma N < 96` (`SOLUTION.md:517`) asserts that `gamma = O(m/n) <= O(1/(gamma n))` when `gamma >= 1/sqrt(n)`. That needs `gamma m = O(1)`, which is not assumed. In this case the target is `Omega(gamma)`, and the statistical term does not supply it.

| n | m | gamma | 1/(gamma n) | Ratio |
|---|---|---|---|---|
| 1e8 | 5e5 | 8.9e-4 | 1.1e-5 | 79 |
| 1e10 | 5e7 | 8.9e-4 | 1.1e-7 | 7.9e3 |
| 1e12 | 5e9 | 8.9e-4 | 1.1e-9 | 7.9e5 |

**Fix (complete).** Send `gamma N < 96` to the 1-D coupling argument already in Step 2. There `gamma <= 0.19 m/n`, so `gamma/2 <= m/(8 eps n)` and `eta_1 = gamma/2`. The coupling then gives `Omega(eta_1^2/gamma) = Omega(gamma)`. The theorem survives.

### R2-P1-5. The strongly convex DISA rate is false at `d = 1` (P1-10 only partly fixed)

The added bias term is multiplied by `log d`, which is 0 at `d = 1` (`SOLUTION.md:245, 247`). For `M = 0` the theorem therefore still claims `O(1/n)` for every `K <= n/2`. My Round-1 counterexample was one-dimensional, and the document cites the same 1-D quadratic family as proof that the term is essential.

Exact computation with `K = n/8` gives a risk that converges to `2.67e-3`, while the stated bound goes to 0. With `Theta = [-3, 3]` (`L = 12`, `beta = 3`, `gamma = 1`), the ratio of risk to the stated expression is:

| n | 2^18 | 2^20 | 2^24 |
|---|---|---|---|
| Ratio | 1.6 | 6.5 | 104 |

**Fix.** Write `log(ed)` (or `1 + log d`) everywhere, including the `(log d)/n` table entries and `K = sqrt(n/log d)`. `verify.py` runs this exact example and never compares it with the stated bound.

### R2-P1-6. Strongly convex comparisons with DP are still overclaimed (residue of P0-1)

The general convex comparison was corrected. The strongly convex one was not.

- **Theorem 2.2** (`SOLUTION.md:298`) says the Newton method "beats adaptive DP `md/(gamma eps^2 n^2)` whenever `m << n^{2/3}`".
- **Table rows 160-162** say "Beats `md/(eps^2 n^2)`". Row 160 has no condition, row 161 gives only `m << sqrt(n)`, and row 162 only `m << n^{2/3}`.

All of these also need `md >> eps^2 n` (times `log d` for DISA), because the `1/n` term is present. In the data-aware column they need `m << d/eps^2` as well.

| n | m | d | DISA | Newton | DP total | DP privacy term |
|---|---|---|---|---|---|---|
| 1e6 | 100 | 100 | 4.6e-6 | 1.0e-6 | 1.0e-6 | 1.0e-8 |
| 1e8 | 1000 | 1000 | 6.9e-8 | 1.0e-8 | 1.0e-8 | 1.0e-10 |

(Unit constants, `eps = 1`, oblivious rates.) Nothing beats DP here, and DISA is worse by `log d`. The remark at line 250, "exponentially smaller in `d` than DP's `d/(eps^2 n^2)`", compares different powers of `n` and should go.

**Fix.** Add the missing conditions, or say "matches or beats".

### R2-P1-7. Under Definition 4 as written, the "tight up to logs" claim fails

Definition 4 (`SOLUTION.md:133-135`) requires transcript DP for "any adaptive adversary", and Section 2.2 allows that adversary to read `S_0`. Such an adversary can delete `m` records of value `+1` if `z_1 = +1`, and `m` of value `-1` otherwise. Neighbouring datasets then lead to surviving sets that differ in about `2m` records.

For the DP-composition baseline this gives a mean shift of order `eps sqrt(m)` standard deviations. With a per-round noise scale 1.5 times the standard composition value, the last release alone has `delta(eps = 1) = 0.23` at `m = 100`, and about 1 at `m = 1e4`. The baseline therefore does not satisfy Definition 4, and the matching upper bound is not in the class. The **lower bound is unaffected**, because it uses an oblivious sequence.

**Fix.** In the DP clause, let the adversary choose record **indices** from past outputs only, not from `S_0`.

### R2-P1-8. Two bibliography titles are invented

| Entry | Title in `SOLUTION.md` | Actual title |
|---|---|---|
| `2502.17323` | "Minimax lower bounds on machine unlearning time" | *When to Forget? Complexity Trade-offs in Machine Unlearning* (Van Waerebeke, Lorenzi, Neglia, Scaman) |
| `2412.09119` | "Utility, time, and space trade-offs in machine unlearning and separations from differential privacy" | *The Utility and Complexity of in- and out-of-Distribution Machine Unlearning* (Allouah, Kazdan, Guerraoui, Koyejo) |

The invented titles paraphrase my Round-1 "Must add" table, so the papers were apparently not opened. Van Waerebeke et al. also prove **upper and lower** bounds, for strongly convex losses and a method that cannot access the forget set. Correct the table rows and the bibliography.

## 3. Remaining P2 findings

1. **Theorem 4(b).1 at `d = 1`.** "`alpha^2 > 1/12` forces excess risk at least `c_0 eta`" is false there. The zero-risk estimator `sign(p)/sqrt(3)` has `alpha^2 = 0.089 > 1/12`. For `d >= 2` the claim holds with `c_0 >= 0.035`. Send `d = 1` to the 1-D coupling case.
2. **Kuang–Xia is paralleled incorrectly** (lines 72 and 478). Their criterion compares the **full released sequence** with matched retraining under the same noise rule, for adaptive deletions. Their correlated random walk meets that criterion without the factor `M`, so it is not a "marginal" bypass. The tree mechanism likewise matches retraining with the same tree noise as a whole sequence. Say that Proposition 4.1's escape also holds at this intermediate, transcript level.
3. **Proposition 4.1 hypotheses.** The tree is built over a deletion order known at training time. State this, or use a prefix-sum tree over the stream of deletion requests, which avoids it. Also state `m <= n/2` and `eps_DP <= 1`.
4. **Theorem 5(b), single-shot case.** Arora et al. already give the optimal `1/sqrt(n) + sqrt(d)/(n eps)` rate for convex stationarity, and your instance is convex. Credit them. Only the `sqrt(md)` joint version is new.
5. **Theorem 3's effective range.** The hypotheses `alpha <= m/(4000n)` and `alpha >= 1/(16 sqrt(n))` force `m >= 250 sqrt(n)` and `n >= 1e6`, so "`n >= 120`, `m >= 30`" is misleading. Say also that the risk guarantee must hold for any set of surviving record IDs. The executive summary should list the conditions on `d` and `delta`.
6. **Cherapanamjeri et al.** study **realizability testing**, not "PAC/VC classification" in general (lines 69 and 328). Name the task.
7. **Solver error in DISA.** The risk proof assumes an exact shard minimizer, but the algorithm is iterative. State the tolerance. One-pass SGD (R2-P1-2) removes the issue in the general convex case.
8. **Section 4.1 proof.** The survivors' average and the original average cover different numbers of iterates. Deletions need the factor `n/(n-m) <= 2`, and insertions need an extra `mLD/n`. The rate is unchanged.
9. **Section 9, item 4** undersells validation subsampling. Total cost `R^{4/3} N^{2/3}` is `o(n)` up to `m << K^{3/2} n^{1/4}`, which improves on `K^2` when `K < sqrt(n)`. The condition `m <~ K^{3/4} n^{1/4}` is the one for `O~(n/K)`.
10. **Bibliography form.** Entry 34 merges eight papers without authors or full titles, and several entries lack author lists.
11. **Tone and leftovers.** Remove the exclamation marks and bold emphasis inside proofs. In `verify.py`, remove "Wait: use logistic loss…" and the references to "Fable".

## 4. Round-1 findings, point by point

**P0: 4 resolved, 2 partial**

| Item | Status | Note |
|---|---|---|
| P0-1 Headline and table | **Partial** | General convex case fixed; strongly convex comparisons remain (R2-P1-6) |
| P0-2 Attribution | Resolved | Gupta, Neel and Regehr (Theorems 5 and 8) credited correctly |
| P0-3 `n^{-1/3}` | Resolved | The replacement proof is correct |
| P0-4 Gate construction | Resolved | Deleted, and listed as open |
| P0-5 Data-aware time | Resolved | Correct for deletions; insertions are R2-P1-3 |
| P0-6 Marginal vs. conditional | **Partial** | R2-P1-1 |

**P1: 10 resolved, 3 partial**

| Item | Status | Note |
|---|---|---|
| P1-1 Conditioning on `Y` | Resolved | Every step checked |
| P1-2 Learning vs. unlearning | Resolved | `2.56e8` is right |
| P1-3 Storage prior work | Resolved | Wording: Section 3, item 6 |
| P1-4 No storage saving | Resolved | Threshold re-derived |
| P1-5 Theorem 2 hypotheses | Resolved | Projection step is valid |
| P1-6 Strongly convex instance | Resolved | `eta = gamma` gives `1/gamma` scaling |
| P1-7 `delta~` condition | Resolved | `16/300 < 1/18`, as needed |
| P1-8 Step 4 | Resolved | Better than my suggestion |
| P1-9 Tree escape | Resolved | Caveats: Section 3, items 2 and 3 |
| P1-10 DISA bias | **Partial** | R2-P1-5 |
| P1-11 Theorem 4(b) | **Partial** | Reduction is valid; one case is wrong (R2-P1-4) |
| P1-12 Bit-exactness | **Partial** | Exactness holds; time and accuracy do not follow (R2-P1-2, R2-P1-3) |
| P1-13 Adversary scope | Resolved | Restricted to oblivious |

**P2: 12 resolved, 1 partial.** P2-1 to P2-12 are resolved. On P2-7, the "tight up to logs" wording is right once Definition 4 is fixed (R2-P1-7). P2-13 (bibliography) is **partial**, because of R2-P1-8 and entry 34.

**Count: 26 of 32 fully resolved, 6 partial, none ignored.**

## 5. What I attacked and could not break

**Theorem 3**
- `T > 2n/(3m)` for all `n/m >= 4`. The Le Cam bound gives `alpha >= 3/(16 sqrt(n))`, so `T <= n` holds with room to spare.
- `Y` is independent of `w`, `U_r` is a function of `Y`, and the mutual-information chain is valid at every step.
- The risk gap holds. An adversarial grid search found a minimum of `0.0156/(3T-1)`, above the claimed `0.0078/(3T-1)`.
- The Chernoff, Markov, cap-counting and entropy constants, and the smoothness constants (0.797 and 13.1), are correct.

**Theorem 4(a)**
- The triangle-composition formula for `delta~`, the affinity formula and (4) are correct. The document's use of Theorem 2.5 of the KOV paper matches the arXiv version.
- `S_t^{(i)}` is independent of `(B_i, X_i)` given `p` and has the law of `S_t`, so the second moment is exactly `eta` times the unconditional error.
- I rebuilt (6) with its constants. Four Monte Carlo instances of the Gaussian mechanism satisfy it.
- Both rates follow. The proof of the strongly convex one does not need `d >= 100`.

**Proposition 4.1.** Sensitivity `2 sqrt(h+1)`, the node count, the padding and the exact marginal law are correct.

**Theorem 4(b).** The resampled data is i.i.d. given `T`, the index coupling is valid, and the group-privacy step is correct. At the actual hypothesis `delta = 1e-8 eps^2` (with `d = 1`), my worst values were `E[A_1^2] = 1.36 eps^2` and `E[C_1] = 0.44 sqrt(delta)`, against claims of 25 and 8.

**Theorem 1(b).** For `d >= 2`, the bias term matches Theorem 1 of Zhang–Duchi–Wainwright. The good/depleted shard argument holds in both cases.

**Theorem 2.** Residual (2), the projection step, the noise term, the exponent 1/7 and the threshold `eps^2 n^{6/5} m^{1/5}` are correct. The strongly convex rate agrees with Theorem 8 of Regehr et al.

**Theorem 5.** The pigeonhole bound, the Pinelis constant, the quantifier argument, the deletion running time and the Huber-quadratic proof are correct.

## 6. `verify.py`

It exits 0 in about 3 seconds. It is better than Round 1: the entropy check, the pigeonhole cases and the solver-error check are real tests. Several "PASS" lines still establish little.

| Module | Problem |
|---|---|
| 6 (SPIDER) | Checks only the number of gradient calls. With the step size set to **0**, or to **-50 with the worst candidate selected**, the whole suite still passes. |
| 5 (Theorem 4a) | Inequality (6) is never tested. The "`1/gamma` scaling" check divides a formula by itself. |
| 5 (Tree) | Asserts `k + (h+1-k) = h+1`. No suffix sum or privacy loss is computed. |
| 5 (Theorem 4b) | Uses `delta = 1e-12 eps^2`, not the theorem's `1e-8 eps^2/d`, and a single ratio `n/m = 200`. The case in R2-P1-4 is untested. |
| 2 (DISA) | Never compares the 1-D risk with the stated bound (R2-P1-5). No general convex risk, solver cost or insertion test. |
| 1 (Baselines) | The docstring promises "data-aware risk scaling", which is not tested. |

The claim in `REVISION_NOTES.md` that the rewrite eliminates "every vacuous check" should be withdrawn.

## 7. Literature check

I compared 20 arXiv entries with their abstracts, and read the relevant parts of Kuang–Xia, Regehr et al., Gupta et al., Neel et al., Zhang–Duchi–Wainwright, Kairouz–Oh–Viswanath, Cherapanamjeri et al. and Radić et al.

- **Accurate:** Regehr et al. (Theorems 5 and 8, and the open question about avoiding a full pass), Neel et al. (adaptivity remark, Section 4, "perfect"), Gupta et al. (Definition 2.3, one-sided) and Radić et al. (summing information over requests).
- **Needs correction:** R2-P1-8 and Section 3, items 2, 4 and 6.
- **One-pass SGD baseline:** stated correctly, and the comparison with APCO is fair.
- **Novelty:** two further searches found no earlier `d/alpha` storage bound for smooth SCO, and no earlier deterministic-sharding result with these risk bounds. That is absence of evidence only.

## 8. Required changes and file integrity

**Before acceptance**
1. Split Definition 1 into oblivious and adaptive versions (R2-P1-1).
2. Use one-pass SGD on shards in general convex DISA, and correct the APCO time (R2-P1-2).
3. Add the shard-load condition to Theorems 1(b) and 5(a) (R2-P1-3).
4. Move `gamma N < 96` to the 1-D coupling case (R2-P1-4).
5. Replace `log d` by `log(ed)` (R2-P1-5).
6. Add the missing conditions to the strongly convex comparisons (R2-P1-6).
7. Restrict the DP adversary in Definition 4 (R2-P1-7).
8. Correct the two titles and their descriptions (R2-P1-8).

The P2 items should be fixed in the same pass. I would accept after checking these edits; no new theorem is needed.

**SHA-256, identical before and after the audit**

```
1dac764300bc4c3dcdbff63cc5569e3adef6aaf4fd557d309eafc0f5ea9f0a72  REFEREE_FABLE.md
fab488a49f66a31ded44b3e3eab711a2f6107e20a0600453683fd00b53296d2c  REVISION_NOTES.md
30aa11a5351614911318a1af767d4d6fb3ef94617fbb93b15ddb87f8c99247cf  SOLUTION.md
c55ffa1777a17c5c58264fd402fb75c1547779024b9521568b3cdf9520fdda1a  verify.py
```
