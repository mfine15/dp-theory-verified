# Round-2 Referee Report: DP Open Problem #33 (Multi-Party CDP, Decentralized / Gossip DP)

**Files audited:** `SOLUTION.md` (396 lines), `verify.py` (1245 lines), `REVISION_NOTES.md`, against `REFEREE_FABLE.md`. None was modified (hashes at the end).
**Date:** 2026-12-16

## Verdict: MINOR REVISION

- **P0: none remain.** All four Round-1 P0 items are resolved, and I could not break the repaired theorems.
- **P1: four remain.** One displayed bound is false for large delta, one reduction does not cover small eps, four bibliography rows are wrong, and Section 4 reports checks that `verify.py` does not perform.
- **P2: eleven remain**, all local.

Each P1 has a short fix, given below. None changes a headline result. I would accept after those four are fixed, without another full review.

| P1 | Where | Problem | Origin |
|---|---|---|---|
| R2-1 | Thm 2.6(1) | Local-DP floor is false when delta is much larger than eps | In Round 1 too; **I missed it** |
| R2-2 | Thm 3.1, Part B | O(1/eps) loss is not absorbed into c when eps is small | **New**, introduced by the repair |
| R2-3 | Section 1 table | Wrong titles or authors in four rows | **New**, introduced by the repair |
| R2-4 | Section 4, `verify.py` | One false numerical claim; several claimed checks absent | Partly Round-1 P1-8, partly new |

---

## P1: must fix before acceptance

### R2-1. Theorem 2.6(1): the noise lower bound is false for delta much larger than eps

The theorem allows every eps in (0,1] and delta in (0,1/4), and says neighbour privacy forces `sigma = Omega(sqrt(ln(1/delta))/eps)`. The exact Gaussian-mechanism condition (sensitivity 1) says otherwise:

| eps | delta | Smallest sigma that is (eps, delta)-DP | sqrt(ln(1/delta))/eps | Ratio |
|---|---|---|---|---|
| 1 | 0.2 | 0.836 | 1.27 | 0.66 |
| 0.1 | 0.2 | 1.66 | 12.7 | 0.13 |
| 0.01 | 0.2 | 1.93 | 127 | 0.015 |
| 0.001 | 0.2 | 1.97 | 1269 | 0.0016 |
| 0.0001 | eps/4 | 6360 | 3.25e4 | 0.20 |
| 0.0001 | eps^2/4 | 3.40e4 | 4.45e4 | 0.77 |

As eps goes to 0 with delta fixed, a constant sigma suffices, so no absolute constant works. Even delta = eps/4 decays slowly. The RMSE lower bound, the "Local DP floor" sentence and Executive Verdict item 2 inherit the error.

**Fix.** Assume `delta <= c_0 eps^2` in part 1, as Theorem 2.4's tightness clause already does. Also change "for every r >= 0" to r >= 1: at r = 0 nothing is sent, so no noise is forced.

My Round-1 report called this floor correct. That was my error.

### R2-2. Part B does not cover small eps for three of the four embeddings

The {0,1} to {-1,+1} repair releases noisy Hamming weights with DLap(e^-eps) noise. The resulting error is `4 alpha + O(1/eps)`. The text absorbs 2 eps and 4 alpha into the constant c but never addresses the additive O(1/eps). That term is below `n^(1/6)/(c e^(c eps))` only if eps >= C n^(-1/6), and below `sqrt(n)/(c e^(c eps))` only if eps >= C/sqrt(n). Theorem 3.1 states no such restriction.

With the paper's own constants, 4·(4/eps)·ln(4/0.0005) at eps = n^(-1/6) and n = 10^12 is 14,380, against n^(1/6) = 100.

So OT and KA necessity are unproved at small eps for IP_m over {0,1}, MAJ_m and Q_m. The direct {-1,+1} embedding of IP_m is unaffected.

**Fix (removes the loss completely).** Release the weights at a fixed level eps_0 = 10 rather than eps. Then:
- both noises are exactly 0 except with probability at most 1.82e-4, which is under the 0.0005 budget;
- the error is exactly 4 alpha (2 alpha for Q_m), with no additive term;
- the two-party protocol is (eps + 10, delta)-CDP, and e^(c(eps+10)) differs from e^(c eps) by a constant factor, which c' absorbs.

### R2-3. Four rows of the "Verified" bibliography are wrong

I compared all 20 arXiv IDs with the arXiv records. Every ID is correct, but:

| ID | `SOLUTION.md` says | arXiv says |
|---|---|---|
| 2301.00104 | Ghazi, Kamath, Kumar, Manurangsi, **Moshkovitz** | Ghazi, **Ilango**, Kamath, Kumar, Manurangsi. There is no Moshkovitz. |
| 2510.19934 | *Tight Privacy Analysis for Decentralized Federated Learning via f-DP* | *Mitigating Privacy-Utility Trade-off in Decentralized Federated Learning via f-Differential Privacy* |
| 1210.4728 | *Source Location with Vertex-Connectivity Demands* | *Approximating Source Location and Star Survivable Network Problems* |
| 1111.4825 | *Distributed Finite-Time Average Consensus via Minimal Polynomials* | *Chebyshev Polynomials in Distributed Consensus Applications* |

The last row also misattributes the result. That paper only *mentions* minimal-polynomial finite-time consensus in its introduction and credits its references [27] and [28]: **Sundaram and Hadjicostis (ACC 2007)** and **Yuan, Stan, Shi, Goncalves (CDC 2009)**. Cite those for the result, here and in Theorem 2.6(3). It remains a fair citation for Chebyshev consensus.

All four rows were added in this revision. A survey headed "Verified" cannot contain titles and authors that do not match the papers.

### R2-4. Section 4 reports checks that were not run

| Section 4 claim | Fact |
|---|---|
| The C_4 joint-view enumerator (M = 3, eps = 0.7) shows "strict violation (> eps)" at w = (0.3, 0.3, 0.3, 0.3) | **False.** Calling the authors' own function gives a loss of **0.496 < 0.7**. Wrap-around at M = 3 hides the infeasibility. The real test is a separate M = 101 convolution at W_C = 0.9 (loss 0.793). |
| "Numerically verifies ... broom-vs.-spider separation" | No such check. "Spider" does not occur in `verify.py`. Test 2f also only evaluates two closed-form formulas. |
| BGW test verifies "Shamir t-privacy" | Not tested. With degree-0 "sharing", where every share **equals the secret**, Test 4 passes on 9 of 12 seeds. |
| r = 1 check on K_100 | The code uses K_1000. |

The docstring says "Every check is mutation-sensitive". I ran ten mutations. Four are caught reliably (bad `n_lengths`, no modular reduction, halved correlated noise, a tighter Le Cam bound). These three destroy privacy and still exit 0:
- all noise on node 0 in the **actual protocol run** of Test 2d (only the separate C_4 enumerator catches that idea);
- every edge mask replaced by the public constant 7;
- all BGW noise drawn by a single party.

Test 4 is also statistically fragile: the *unmodified* test fails on 3 of 25 other seeds (80 trials, 28% tolerance).

**Fix.** Correct the four statements and the docstring. Better, add an exact t-privacy check for Shamir over a small field, feed the Test 2d weights through a component-weight or joint-view check, and raise the trial count.

---

## P2: minor

1. **Theorem 2.4 is applied outside its model.** Section 3.1 and Open Question 4 say it "proves" an Omega(sqrt(m)/eps) barrier over **public broadcast**. Its model is private pairwise channels, and on the complete graph nu_t(K_m) = 1 for t < m/2, so the formula gives only Omega(1). The broadcast claim is true: take singleton C_j and give the transcript to the adversary in Lemma 2.2. State that as a separate corollary, or cite Chan-Shi-Song. (Round 1 used the same loose wording.)
2. **2-party parameters.** STOC 2022 extends to **delta <= 1/n^2**; the text says only "sufficiently small" or nothing. CRYPTO 2025 (Theorem 5.3) needs **eps <= log^0.9 n** and large n. State both.
3. **Outdated information-theoretic bound.** Part D quotes Omega(sqrt(n)/log n). STOC 2022 gives Omega_eps(sqrt(n)) at constant confidence, as its own text notes.
4. **Executive Verdict, one-step transition.** "Sharp when kappa = d_max" omits `< n/2`. It fails on K_4 (nu_2 = 2 at k = 2 < kappa = 3) and K_5. Corollary 2.5(1) itself is correct.
5. **Source-location wording.** "At least k+1 internally vertex-disjoint paths to H" is false if paths may share an endpoint in H. On a cycle with H = {h} and k = 1, every v has 2 such paths, yet V \ {h} has boundary 1 and misses H. The paths must be disjoint except at v, which is the kappa-hat definition.
6. **Wrap-around proof is not uniform.** With M as displayed, `(M+n)^2 Pr[...] <= beta^2 2 tau/eps^2` does not follow for astronomically small beta (fails at n = 2, eps = 1, ln(1/beta) = 10^5). Evaluating the MGF at s = 3 eps/4 gives beta^3 and fixes it for eps <= 1. Also, the constant-output rule should trigger at (1+beta) sqrt(2 tau*)/eps >= n/2 to justify the stated min.
7. **B_corr is ambiguous.** Its two cases overlap for r >= 1/(2 gamma). Write it as a min there.
8. **Broom leaf count.** A path with L leaves attached at one end has L + 1 leaves, not L. Attach L - 1 so both trees have the same nu_1. The spider also needs padding when L does not divide n - 1. The asymptotics are unaffected.
9. **Corollary 2.5(2) endpoints.** A cycle is not a tree, a tree has at least 2 leaves, and at most n - 1. State alpha = 0 and alpha = 1 separately.
10. **"Exact constant ratio for k = 1"** (Theorem 2.4) is unsupported. The proof gives unspecified constants. What is exact is tau_1* = nu_1 when kappa(G) = 1.
11. **Case 3 does not cover "all eps in (1/8, 1]".** The switch is at eps = 2 artanh(1/16) = 0.12516 for delta = 0. Harmless, since the cases are split by theta and are exhaustive.

---

## Round-1 findings, point by point

| Round-1 item | Status | Notes |
|---|---|---|
| **P0-1** Tightness, missing min | **Resolved** | Both caps restored; k = O(1) and eps >= c/sqrt(nu_k) stated; "complete characterization" withdrawn; both counterexamples correct |
| **P0-2** Residual variance | **Resolved** | r >= 1/(2 gamma) added; intermediate step now correct |
| **P0-3** Chebyshev, conductance | **Resolved** | Both hypotheses are the right ones; both proofs check |
| **P0-4** Trust Graphs, BNO, CSS | **Resolved** | Prominent and fair; constant 2 Delta^2 OPT_LP/eps^2 quoted correctly |
| **P1-1** Lower-bound proof gaps | **Resolved** | All three cases verified; only the P2-11 wording |
| **P1-2** k < min(kappa, n/2) | **Resolved** in the corollary | Executive Verdict lags (P2-4) |
| **P1-3** Shuffle attribution | **Resolved** | |
| **P1-4** Per-node RMSE | **Resolved** | But see R2-1 for the same display |
| **P1-5** Common output | **Resolved** | |
| **P1-6** Domain, delta, error range | **Mostly resolved** | Identities and 1/(3n) correct; new gap R2-2 |
| **P1-7** Scalar summation | **Resolved in substance** | Wrong theorem cited (P2-1) |
| **P1-8** `verify.py` | **Partly resolved** | Much stronger; see R2-4 |
| **P1-9** Other prior art | **Partly resolved** | Right papers and positioning; metadata wrong (R2-3) |
| **P2-1** Sharp Lemma 2.3 | **Resolved** | Identity and attainment verified |
| **P2-2** Ratio >= 2 | **Resolved** | |
| **P2-3** Public randomness | **Resolved** | |
| **P2-4** Heavy hitters, Fano | **Resolved** | Every constant checked |
| **P2-5** Wrap-around | **Mostly resolved** | P2-6 above |
| **P2-6** Fixed point | **Resolved** | |
| **P2-7, 8, 9, 10, 11** | **Resolved** | |

---

## What I attacked and could not break

**Theorem 2.4**
- *Case 1:* TV < 0.38 on a grid of 1,000 eps values in (0, 1/4] and n up to 10^6. The comparison with min(nu, sqrt(nu)/(eps + sqrt(delta))) is correct.
- *Case 2:* re-derived the likelihood ratio, the KL bound 4 gamma^2 m' theta, Pinsker, both branches of gamma m' >= 4 sqrt(m'), the Cantelli constant 1/5, and 0.123 and 0.03.
- *Case 3:* re-derived the symmetrization, the fourth moment (v_0 + 3 v_0^2), the Hölder step and the constant (1-theta)/(2 sqrt(10)). The l1 inequality held on 400 random Poisson-binomial posteriors.
- *Heavy hitters:* the KL, Bernstein, union-bound and Fano constants all hold for D from 2^16 to 2^60, m' from the threshold to 10^9 times it, and eps from 10^-6 to 1. The reduction for small D is sound under the stated delta condition.
- *Upper bound:* exact RMSE including wrap-around, at the displayed modulus, is at most 0.986 of the stated bound on 18 settings.

**Small-eps counterexamples.** Both are right. The broom/spider pair works for eps = L^(-a) with every a > 1/2 (broom O(L + 1/eps), spider Omega(L^(a+1/2))), so the threshold eps ~ 1/sqrt(nu_k) is genuinely sharp. The authors could claim this.

**Lemma 2.1 and Corollary 2.5(1).** No violation over all 3,806 (graph, k) pairs on labelled connected graphs with n <= 5.

**Theorem 2.6**
- *Part 2, utility:* exact eigen-computation on 21 graphs (cycles, cliques up to K_200, paths, stars, a barbell, random graphs) and 15 values of r. No violation of the d_max/(e r) bound, the mu_2 bound for (2r+1) gamma >= 1, the per-node bias, or the Chebyshev envelope. The d_max/(e r) bound is nearly attained (ratio 0.967).
- *Part 2, privacy:* exact (eps, delta) tested over all coalitions up to size 3 on the small graphs, with the stated noise levels: 0 failures in 368 tests.
- *Part 3:* light cone correct. The inequality 1/T_r >= e^(-2r sqrt(gamma)/(1-gamma)) has no violation on a grid. The conductance bound survived 400 random time-varying bounded-weight runs on K_12 x K_2.

**Theorem 3.1.** The cut and partition view-containment arguments, the coalition sizes, MAJ_m padding, the {-1,+1} identities, (2 eps, delta) composition, the common-output use in Regimes II and III, the single-output remark for OT, and the black-box composition with GKMRV are correct, apart from R2-2. I re-read the theorem statements in both papers.

**Prior-art positioning.** Trust Graphs (LP, robust LP, Theorems 4-5 and 9-10), BNO Lemma 5.1 and DECOR Theorem 6 are described accurately. DECOR's a_q deletes *exactly* q vertices, whereas the a_k here uses at most k; say so. For Chan-Shi-Song I again confirmed only title, authors and venue, not the theorem.

**`verify.py`** exits 0 in about 4.6 s.

---

## Fix list for acceptance

1. **R2-1** Add `delta <= c_0 eps^2` (and r >= 1) to Theorem 2.6(1) and Executive Verdict item 2.
2. **R2-2** Release Hamming weights at eps_0 = 10 in Part B; replace `4 alpha + O(1/eps)` by `4 alpha`.
3. **R2-3** Correct the four bibliography rows; credit Sundaram-Hadjicostis for finite-time consensus.
4. **R2-4** Make Section 4 and the docstring match the code.
5. P2 items 1-11. Items 1, 2 and 4 matter most, because readers will quote those statements.

---

## Reproducer (Python 3 stdlib; run in the `prob-33` directory)

```python
import math, sys
from statistics import NormalDist
sys.dont_write_bytecode = True
import verify as v
Phi = NormalDist().cdf

# R2-1: sigma = 2 is (0.001, 0.2)-DP, while sqrt(ln(1/delta))/eps = 1269
s, e, d = 2.0, 1e-3, 0.2
assert Phi(1/(2*s) - e*s) - math.exp(e)*Phi(-1/(2*s) - e*s) <= d
assert math.sqrt(math.log(1/d))/e > 600*s

# R2-2: additive loss beats the OT threshold; releasing at eps_0 = 10 removes it
n = 1e12; e = n**(-1/6)
assert 4*(4/e)*math.log(4/.0005) > 100*n**(1/6)
assert 2*(2*math.exp(-10)/(1 + math.exp(-10))) < .0005

# R2-4: the claimed violation at w = 0.3 does not occur
assert v.exact_c4_joint_view_privacy_loss([.3]*4, .7, 3) < .5

# P2-1: nu_t(K_m) = 1 for t < m/2, so Theorem 2.4 gives no sqrt(m) over K_m
assert all(9//(9 - t) == 1 for t in range(5))
print("all Round-2 reproducer checks pass")
```

## File integrity (SHA-256, identical before and after)

```
82c855abaec57a4e7249cfe5975ade76eebd7d905d3b21da2ad2329c98facfb0  REFEREE_FABLE.md
91d377fef11cc0f21414113ba8c1081888121602a7439959cbab53d827a9067e  REVISION_NOTES.md
5f90193157304c226f56fb5313173db28eeb1e5ac59f4eea94a661c8bbd89afc  SOLUTION.md
4ada7132ae72567a27691f61a2348e9ba776a907cdff2f44171bc89de8a71f8e  verify.py
```
