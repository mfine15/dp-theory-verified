# Referee Report: DP Open Problem #33 (Multi-Party CDP, Decentralized / Gossip DP)

**Files audited:** `SOLUTION.md` (292 lines), `verify.py` (925 lines). Neither was modified.
**Date:** 2026-12-16

## Verdict: MAJOR REVISION (not acceptable to STOC/FOCS/CRYPTO as written)

The combinatorial core and the pure-DP protocol are correct. I tried to break them and could not. However:

- Five displayed claims are **false**, each with an explicit counterexample (P0-1 to P0-3).
- The word "tight" fails by a polynomial factor in part of the stated parameter range (P0-1).
- The closest prior paper, *Differential Privacy on Trust Graphs* (ITCS 2025), is **not cited**. It already contains the same protocol template with the same constant (P0-4).

All of this can be repaired. After repair, the surviving contribution is narrower than "substantially solved / complete characterization".

| Item | Status |
|---|---|
| Lemma 2.1 (1)-(3), uncrossing and k=1 | **Correct** |
| Lemma 2.2, factorization | **Correct**; small gap with public randomness and delta > 0 (P2) |
| Lemma 2.3, Le Cam bound | **Correct but not sharp**; optimal bound given in P2 |
| Thm 2.4, summation upper bound, exact pure DP over Z_M | **Privacy correct**, including wrap-around |
| Thm 2.4, summation lower bound | True for k >= 1 after repair; **false at k = 0**; proof has gaps (P1-1) |
| Thm 2.4, item 2 (mean) | **False as displayed** (P0-1) |
| Thm 2.4, "tight matching" | **False for eps << 1/sqrt(nu_k)** (P0-1) |
| Cor 2.5(1) | **False for k >= n/2**; expansion remark is nearly vacuous (P1-2) |
| Cor 2.5(2), hierarchy | Needs an eps range; shuffle comparison is wrong (P0-1, P1-3) |
| Thm 2.6(1), uncorrelated gossip | Privacy floor correct; RMSE formula wrong per node (P1-4) |
| Thm 2.6(2), correlated gossip | Privacy correct; **standard-gossip RMSE bound false for small r** (P0-2) |
| Thm 2.6(3), lower bounds | Light-cone correct; **Chebyshev and conductance bounds false** (P0-3) |
| Thm 3.1, Regime I | Correct (one overstated phrase) |
| Thm 3.1, Regimes II and III | Structure correct; **missing hypothesis and input-domain mismatch** (P1-5, P1-6) |
| `verify.py` | Exits 0, but several advertised checks test nothing (P1-8) |

---

## P0: must fix (false statements, or missing prior art that changes the claim)

### P0-1. "Tight" and "complete characterization" fail for small eps; the mean bound is false as displayed

Theorem 2.4 and Corollary 2.5 are stated for all eps in (0, 1]. The lower bound is `min(nu_k, sqrt(nu_k)/eps)`; the upper bound is `sqrt(2 tau*)/eps`. These match only when **eps >= c/sqrt(nu_k)** and k = O(1).

**(a) The mean bound is literally false.** Item 2 drops the `min` and claims `Omega(sqrt(nu_k)/((eps + sqrt(delta)) n)) <= Err`. Fix any G and let eps -> 0 with delta = 0. The left side diverges, yet outputting 1/2 always has error at most 1/2.

**(b) The protocol can be polynomially suboptimal.** Take a clique K_N with L pendant leaves attached to distinct clique vertices, and k = 1. Then nu_1 = tau_1* = L. Alternative protocol: ignore the leaves (guess L/2) and run the masked protocol on the clique only, with weights 1/(N-1).
- Error of the alternative: at most `L/2 + sqrt(2N/(N-1))/eps`.
- With L = N^(2/3) and eps = 1/L this is O(N^(2/3)).
- The paper's bound is `sqrt(2L)/eps` = 1.41 N, so even clipped at n it is worse by about N^(1/3).
- Numerically at N = 10^6: paper 1.4e6 (trivial bound n is about 1.0e6), alternative 1.9e4.

**(c) nu_k does not determine the minimax error.** Compare two trees with the same n and, up to +1, the same nu_1 = L = n^(2/3), at eps = 1/L:
- *Broom* (path with L leaves at one end): ignoring the leaves gives error O(L + 1/eps) = O(n^(2/3)).
- *Spider* (L legs of length s = n/L): set every input in a leg to one common bit. Group privacy makes each leg (s·eps)-DP toward the hub, with s·eps <= 1. The paper's own argument then gives error Omega(min(n, sqrt(L)/eps)) = Omega(n).

So Corollary 2.5's "exact summation error Theta(n^(alpha/2)/eps)" for "a tree with n^alpha leaves" is not a function of the leaf count in this range.

**The same issue hits heavy hitters:** when nu_k << log D / eps^2 the lower bound is nu_k while the upper bound is at least log D / eps.

**Fix.** State tightness only for k = O(1) and eps >= c/sqrt(nu_k) (heavy hitters: nu_k >= C log D / eps^2). Restore the `min` in item 2. Delete "complete combinatorial characterization", or find the correct size-weighted invariant for small eps. The spider/broom pair shows component *sizes* must enter.

### P0-2. Theorem 2.6(2): the standard-gossip RMSE bound is false for r < 1/(2 gamma)

The theorem bounds residual variance by `min(d_max/(e r), mu_2 (1-gamma)^(2r))` for every r. The second term is valid only once `mu_2 >= 1/(alpha(2r+1))`, that is, for r >= 1/(2 gamma). The proof sketch says so, but the theorem omits the condition.

Counterexample: cycles, r = 1, k = 1, delta = 1e-6, theorem's own noise levels.

| Graph, eps | True Var / sigma_corr^2 | Claimed `min` | Constant C needed in the O(sqrt(ln 1/delta)/eps) term |
|---|---|---|---|
| C_30, 0.1 | 0.250 | 4.3e-2 | 49 |
| C_100, 0.1 | 0.250 | 3.9e-3 | 472 |
| C_200, 0.01 | 0.250 | 9.9e-4 | 1513 |

The needed "constant" is unbounded, so the displayed inequality is false.

There is also a **wrong intermediate inequality** in the sketch: `f(t) <= 1/(e alpha (2r+1))`. The true maximum is `(2r/(2r+1))^(2r) / (alpha(2r+1))`, and `(2r/(2r+1))^(2r) >= 1/e`, so the direction is reversed (r = 1: 0.1481/alpha versus claimed 0.1226/alpha). K_1000 at r = 1 violates it as an actual variance (0.12475 > 0.12263). The *final* bound `d_max/(e r)` is true, since the maximum equals `(1/(2r alpha)) (1 - 1/(2r+1))^(2r+1) <= 1/(2 e r alpha)`. `verify.py` asserts the false intermediate form and passes only because of which graphs it uses.

**Fix.** Use `d_max/(e r)` for all r, and `mu_2 (1-gamma)^(2r)` only for r >= 1/(2 gamma). Correct the intermediate step. The round-count conclusions survive, because they use r >> 1/gamma.

### P0-3. Theorem 2.6(3): two of the three "matching lower bounds" are false

**(a) Chebyshev spectral bound.** It is claimed for *any* polynomial gossip, with cycles and paths as named examples, that bias alpha forces r = Omega((1/sqrt(gamma)) ln(n/alpha)).

Counterexample: C_n has only floor(n/2) distinct non-trivial eigenvalues. The degree-floor(n/2) polynomial `p(x) = prod_i (x - lambda_i)/(1 - lambda_i)` has p(1) = 1 and vanishes on all of them, so it averages **exactly** in floor(n/2) rounds. The claimed bound is Omega(n ln(n/alpha)), which diverges as alpha -> 0.

| n | Rounds used | Max error observed | (1/sqrt(gamma)) ln(n/alpha), alpha = 1e-6 |
|---|---|---|---|
| 30 | 15 | 1e-14 | 165 |
| 120 | 60 | 2e-13 | 711 |
| 240 | 120 | 8e-13 | 1474 |

The error is treating a finite spectrum as "dense in [0, 1-gamma]". Paths fail the same way (at most n-1 roots). This is classical finite-time consensus; see Montijano-Montijano-Sagues, arXiv:1111.4825, for the minimal-polynomial discussion.

**(b) Conductance bottleneck.** Claimed for *any* Markovian gossip with stochastic W_t: r = Omega(1/phi(G)).

Counterexample: G = K_m x K_2 (two cliques joined by a perfect matching), d = m, phi <= 1/m. Let W_1 average across the matching and W_2 average within each clique. Both are symmetric, non-negative, doubly stochastic and supported on G. W_2 W_1 = J/(2m) **exactly**, so r = 2, while the claim demands Omega(m). The proof bounds crossing mass by phi|A| per round, but with general weights the bound is |cut| = phi·d·|A|.

**Fix.** (a) State it for methods that know only the interval [0, 1-gamma], or for a worst-case graph family and r below the number of distinct eigenvalues. (b) Restrict to W_t with edge weights O(1/d_max), such as W = I - alpha L. Remove "matching the Chebyshev polynomial and conductance bottleneck lower bounds" from the Executive Verdict.

### P0-4. The closest prior work is missing

**Ghazi, Kumar, Manurangsi, Wang, *Differential Privacy on Trust Graphs*, ITCS 2025, arXiv:2410.12045.** I read the theorem statements and proofs. It is not mentioned anywhere in `SOLUTION.md`, although the survey is titled "Verified Late-2026".

| `SOLUTION.md` | Trust Graphs (ITCS 2025) |
|---|---|
| Covering LP `min sum w_u`, `sum_{u in C} w_u >= 1` | Same LP form, over closed neighbourhoods N[v] (LP (1)); over N[v] minus T in the robust version (LP (2)) |
| NegBin(w_u) difference noise, random shares mod M, unwrap | Theorem 4: sNB(y_u, 1-e^(-eps/Delta)) noise, random additive shares mod q, unwrap |
| MSE <= 2 tau*/eps^2 | Theorem 4: MSE <= 2 Delta^2 OPT_LP / eps^2 (**same constant**) |
| Lower bound via disjoint isolable sets | Theorem 5 / Lemma 6: packing number, reduction to local DP |
| Robustness to k colluders | Theorems 9-11: up to t compromised neighbours |

The models differ. There the graph encodes *trust*, with everyone else colluding; here it encodes *channels*, with any k nodes colluding. The differences need to be stated as the novelty: cut-based set family, uncrossing bound, and interactive lower bound with sharp eps dependence. The current text presents the protocol as new.

**Also uncredited for the key lower-bound idea:**
- **Beimel, Nissim, Omri, CRYPTO 2008 (arXiv:1103.2626), Section 5 and Lemma 5.1.** A party with at most t neighbours ("lonely") must be private against them, "since this set separates it from the rest of the parties", and so is as limited as a local-model party. This is Lemma 2.2(2) and Theorem 2.4 for singleton C_j. It must be cited.
- **Chan, Shi, Song, ESA 2012.** It is in the survey table, but Theorem 2.4 does not say that its abstract already gives Omega(sqrt(n)) for sparse communication graphs against coalitions, with no round restriction and extending to (eps, delta). (I could access only the abstract and search excerpts; ePrint returned 403.)

---

## P1: serious (proof gaps, wrong corollaries, misattribution)

### P1-1. Gaps in the proof of the summation lower bound
1. **k = 0 is a counterexample.** The theorem allows k = 0, but then only the empty coalition is constrained, and its view is empty. Every party sends its bit in the clear and the error is 0. The claimed bound is Omega(1). Require k >= 1.
2. **eps in (1/8, 1] is not covered.** The proof needs tanh^2(eps/2) + delta <= 1/256, i.e. eps <= 0.125. Larger eps does not follow by monotonicity. *Repair:* under the uniform prior, Lemma 2.2 makes the coordinates independent given the transcript, with expected posterior variance `(1 - LC)/4 >= (1 - tanh^2(eps/2) - delta)/4` each. Hence MSE >= Omega(m') for all eps <= 1, and an anti-concentration step gives the L1 version.
3. **"gamma m' >= 4 sqrt(m')" is false when gamma = 1/4 and m' < 256** (m' = 4 gives 1 versus 8). Handle bounded m' through the central-DP bound.
4. "Chebyshev ... probability >= 0.9" is not what Chebyshev gives. On the difference of the two sums it gives 7/8, and one-sided Cantelli gives 8/9. The conclusion survives with other constants.

### P1-2. Corollary 2.5(1) is false for k >= n/2
"Whenever k < kappa(G), nu_k(G) = 1" fails for **K_4 with k = 2**: kappa = 3, two disjoint edges each have boundary 2, so nu_2 = 2. Exhaustive search over connected graphs with n <= 6 finds 7 violations, all with k >= n/2. In general nu_k(K_n) = floor(n/(n-k)). The correct hypothesis is **k < min(kappa(G), n/2)**.

The remark "in particular k < ceil(h_V(G))" is nearly vacuous. A set of size n/2 has at most n/2 outside neighbours, so h_V <= 1 for even n and the condition covers only k = 0.

The phrase "sharp phase transition at kappa vs. d_max" is justified only when kappa = d_max. Otherwise nu_k may increase gradually in between.

### P1-3. The shuffle-model comparison is wrong
- The n^(1/6) rate is **misattributed** to Cheu et al. (arXiv:1808.01394). It is due to **Balle, Bell, Gascon, Nissim, *The Privacy Blanket of the Shuffle Model*, CRYPTO 2019 (arXiv:1903.02837)**, which proves both bounds and states that Cheu et al.'s single-message real-sum protocol has error O(sqrt(n)).
- It is for **real-valued** inputs in [0,1]. Theorem 2.4 and Corollary 2.5 sum **bits**, where the shuffle model already achieves central-type accuracy (Cheu et al.).
- Matching n^(1/6) at alpha = 1/3 is therefore a numerical coincidence between different problems, not a "tight separation" from the shuffle model. Remove it from the Executive Verdict.

### P1-4. Theorem 2.6(1): the RMSE formula is wrong per node
The claimed `Theta((1-gamma)^r + ...)` omits a factor of up to sqrt(n) in the bias. Part 2 of the same theorem includes it. On a random 8-regular graph with n = 20000 and r = 6, the worst per-node bias is 0.80, while (1-gamma)^r = 0.33. The ratio grows with n. If RMSE is meant as an average over nodes, the upper bound holds, but the matching lower bound then needs a delocalised second eigenvector. Define RMSE and correct the statement.

### P1-5. Theorem 3.1 omits the common-output hypothesis needed for Key Agreement
HMST (STOC 2022) is stated for **common-output** protocols. The CRYPTO 2025 paper says explicitly that the STOC 2022 reduction "only works for CDP two-party protocols that provide the inner-product estimation within the transcript". `SOLUTION.md` never says who receives the output.

- In Regime II, Case 1, if only P_b learns the estimate, it need not lie in View(S). Publishing it requires privacy against S together with P_b, which can have t+1 members.
- The same issue affects the t = 0 eavesdropper case and the Key Agreement claim in Regime III. The OT claim is unaffected, because CRYPTO 2025 needs only one party to see the estimate.

**Fix.** Require that all parties learn the estimate, and in the t = 0 broadcast case that it is part of the transcript.

### P1-6. Both 2-party theorems are misquoted
I checked the papers:
- **Domain.** Both are over **{-1,1}^n**, not {0,1}^n as in the table. The MAJ_m, Q_m and {0,1}-IP_m embeddings yield the {0,1} inner product, so the theorems do not apply "directly as black boxes". *Repair:* `<u,v>_(+-1) = 4<a,b> - 2|a| - 2|b| + n`, releasing noisy |a| and |b|. This is the trick already used for Q_m; apply it to MAJ_m and IP_m, and account for the extra eps, the factor 4 and the small loss in the 0.999 confidence.
- **delta.** CRYPTO 2025, Theorem 1.3 is for (eps, **1/(3n)**)-CDP. The table's "n^(-3)" looks like a misparse of that fraction, and it understates the result.
- **Error range.** STOC 2022 covers error up to sqrt(n)/(c e^(c eps)) at constant confidence. The "log n" in Part D is the loss in McGregor et al. that STOC 2022 *removes*.

### P1-7. "Scalar summation has zero cryptographic barrier" conflicts with Part 1
Over broadcast, or whenever kappa(G) <= t, Theorem 2.4 itself gives an information-theoretic lower bound of order sqrt(nu_t)/eps, up to sqrt(m)/eps. Key agreement plus masking achieves O(1/eps) computationally. There is no barrier in **n**, but there is one in **m**. Rephrase, and consider posing "does o(sqrt(m)/eps) CDP summation imply KA?" as an open question.

### P1-8. `verify.py` overstates what it checks
It exits 0 in 0.5 s. I mutated copies of the file:

| Advertised check | Finding |
|---|---|
| "RMSE independent of n in {100, 1000, 5000}" | The loop variable `n_big` is **never used** in the simulation. Replacing the list by `[0, -7, 10**100]` still passes. |
| "Simulated the exact protocol over Z_M" | No masks, edges, tree or coalition are simulated; it adds x + eta. Removing `% M` still passes. |
| "Pure eps-DP protocol: PASS" | No privacy is tested. Putting **all** noise on node 0, which destroys privacy, still passes. |
| "Graph-topology trichotomy: PASS" | Compares a hard-coded `if/else` with hand-written labels. |
| Residual variance bound | Asserts the false inequality from P0-2 on two lucky graphs. |

Add an exact joint-view DP check on a small graph (code below).

### P1-9. Other uncredited prior art
- **Source location.** By Menger, tau_k(G) is exactly the minimum source set with uniform vertex-connectivity demand k+1 (the kappa-hat source-location variant). Work by Nagamochi, Ishii, Ito, Fukunaga and Kortsarz-Nutov (arXiv:1210.4728) studies this, and the literature reports a polynomial-time algorithm for uniform demands. Lemma 2.1 needs a comparison with it. I did not find the (k+1) nu_k bound stated there, but I could not read every paper.
- **DECOR (arXiv:2405.01031), Theorem 6** already gives collusion-level-q privacy through a_q(G), "the minimum algebraic connectivity across subgraphs obtained by deleting q vertices". That is the paper's `min 1/mu_2(G \ S)` quantity. R_max^(k) is a refinement of it, not a new notion, and GOPA (arXiv:2006.07218) has the same noise structure. The survey row does not say this.
- **Muffliato (arXiv:2206.05091) already uses Chebyshev-accelerated gossip** at rate sqrt(lambda_W), citing Berthier-Bach-Gaillard (arXiv:1805.08531). Cite both for the acceleration.

---

## P2: minor

1. **Lemma 2.3 is not sharp for delta > 0, eps > 0.** The proof discards a term. Keeping it gives **LC <= t^2 + (1 - t^2) delta**, t = tanh(eps/2). This is attained by "reveal with probability delta, else randomized response" (200,000 random pairs: maximum excess 6e-17). Use it, or drop "exact/sharp".
2. **The "empirical 1.75" is an artefact of K_7.** For odd n and k = (n-1)/2, tau_k*/nu_k on K_n equals 2n/(n+1), which tends to **2** (n = 9: 1.80; n = 11: 1.83). Open Question 1 should say sup >= 2. A short random search found nothing above 2.
3. **Public randomness.** Conditional on rho, the marginals need not be (eps, delta)-close when delta > 0. Include rho in the view and average LC over rho; the proof then works.
4. **Heavy hitters lower bound.** The dummy symbol "0 not in [D]" is not a legal input; use a symbol in [D]. The Fano decoding step (separating the planted count from the maximum of the other D-1 counts) is asserted rather than proved.
5. **RMSE "for all eps > 0".** Wrap-around can increase the error beyond |eta|, so the exact constant needs an argument, and beta is unquantified in an RMSE statement. Numerically the claim held at the settings tested.
6. **Mean on [0,1]^n.** The protocol handles integers only. Describe the fixed-point scaling and the modulus.
7. **Regime I, "independent of n and m".** False for Q_m, where Delta = 2m-1 gives O(m/eps).
8. **t = 0 is ambiguous.** Section 3.1 defines it as an external transcript observer, but Regime I at t = 0 on P2P graphs assumes no observer.
9. **"Effective resistance" is a misnomer.** (L^+)_uu is a diagonal pseudoinverse entry, not R_eff(u,v).
10. **Why gossip?** Theorem 2.4's protocol already gives pure DP at central error in diam+1 rounds whenever k < min(kappa, n/2). Explain why linear gossip is still of interest.
11. `Theta` for the round counts should be `O`, unless lower bounds are proved in the stated parameters.

---

## What survived attack

- **Lemma 2.1.** Re-derived by hand, then checked on all 809 (G, k) pairs over connected graphs with 2 <= n <= 6, using independent LP/MILP solvers: no violation of the sandwich.
- **Exact pure DP over Z_M.** Exact convolution for M in {2, 3, 5, 17, 101}, eps in {0.1, 0.5, 1, 3}, weights >= 1: maximum loss is eps to machine precision. Reduction mod M is post-processing, so wrap-around cannot hurt privacy. With weight 0.9 the loss is 1.17 eps, so the LP constraint is needed. A full joint-view enumeration on C_4 (S = {0}, all y_u public, M = 3, eps = 0.7) gives loss 0.41.
- **KL chain in Theorem 2.4** and **the g(r) bound** for heavy hitters: verified by hand and on a wider grid.
- **Correlated-gossip privacy** (Mahalanobis computation), the **Chebyshev upper bound**, and the **light-cone bound**: correct.
- **Part 2 partition arguments**: the coalition sizes, the MAJ_m padding and the black-box composition with GKMRV are correct.

## Literature audit

| Cited work | Result |
|---|---|
| 2502.15629; 2108.07664 | Exist; **theorem parameters misquoted** (P1-6) |
| 1808.01394 (Cheu et al.) | Exists; **wrong result attributed** (P1-3) |
| 2505.19969 (Koskela, Kulkarni) | Exists; retitled in v4 (27 Oct 2026). The row lists the new title and a shortened old one as if two papers. |
| 2510.17480 (MAFALDA-SGD) | Exists; now ICLR 2026, so update the venue |
| 2509.04710 (Li, Zheng, Wang, Jun) | Exists; a vision paper that identifies research opportunities, not a "systematic taxonomy" |
| 2405.01031; 2206.05091; 2006.07218 | Exist; relevance under-reported (P1-9) |
| 2402.07471; 2402.10001 | Exist; described correctly |
| Chan-Shi-Song 2012 | Exists; abstract-level check only |
| Haitner et al. 2018; McGregor et al. 2010; Gertner et al. 2000 | Not re-fetched. Roles consistent with how 2502.15629 and 2108.07664 use this line of work. |

**Should be added:** 2410.12045 (essential), 1103.2626 (essential), 1903.02837, 1805.08531, 1111.4825, 1210.4728. Recent related work: Sabater, Ben Mokhtar, Ramon, *Dropout-Robust Mechanisms for DP and Fully Decentralized Mean Estimation* (PoPETs 2026, arXiv:2506.03746); Li, Su, Wang, Long, Su, f-DP for decentralized FL (NeurIPS 2025, arXiv:2510.19934); Ghazi et al., *Towards Separating Computational and Statistical DP* (FOCS 2023, arXiv:2301.00104).

**Do not rely on** Arora, Chung, Li, Tan, *Separating Key Agreement and Computational DP* (arXiv:2304.07239). It would bear directly on Regime III, but it is **withdrawn**: the authors state that the final conclusion is "not yet proven".

My searches found no 2024-2026 paper that proves the cut-based nu_k / tau_k* bounds or the three-regime multi-party statement. This is absence of evidence from a limited search, not proof of novelty.

---

## Prioritized fix list

1. **P0-1** Restrict tightness to eps >= c/sqrt(nu_k), k = O(1); restore `min` in item 2; drop "complete characterization".
2. **P0-2** Add r >= 1/(2 gamma) to the second variance term; fix the reversed inequality.
3. **P0-3** Restrict or delete the Chebyshev and conductance lower bounds; remove "matching".
4. **P0-4** Cite and compare with Trust Graphs (ITCS 2025) and BNO (CRYPTO 2008); rewrite the novelty claim.
5. **P1-1, P1-2** Require k >= 1; cover eps in (1/8, 1]; fix small m'; use k < min(kappa, n/2).
6. **P1-5, P1-6** Add common output; convert {0,1} to {-1,1}; correct the quoted parameters.
7. **P1-3, P1-4, P1-7** Fix the shuffle attribution and claim, the per-node bias, and the scalar-sum remark.
8. **P1-8** Replace the vacuous tests with real ones.
9. **P1-9 and all P2 items.**

---

## Reproducer (Python 3 stdlib)

```python
import math, itertools
# P1-2: K_4, k=2 < kappa=3, two disjoint 2-isolable sets
V={0,1,2,3}; bd=lambda C: V-C                      # boundary in a clique
assert len(bd({0,1}))<=2 and len(bd({2,3}))<=2     # nu_2 >= 2

# P0-3(b): K_m x K_2 averages exactly in 2 rounds although 1/phi >= m
m=50; x=[float(i*i%7) for i in range(2*m)]; avg=sum(x)/(2*m)
y=[(x[i]+x[(i+m)%(2*m)])/2 for i in range(2*m)]
z=[sum(y[:m])/m]*m+[sum(y[m:])/m]*m
assert max(abs(t-avg) for t in z)<1e-12

# P0-3(a): exact polynomial gossip on C_n in n/2 rounds (W = I - L/4)
n=30; lam=[(1+math.cos(2*math.pi*j/n))/2 for j in range(1,n//2+1)]
pts=[1.0]; rem=lam[:]
while rem:                                         # Leja order, for stability
    b=max(rem,key=lambda t:sum(math.log(abs(t-p)) for p in pts)); rem.remove(b); pts.append(b)
v=[1.0 if i<n//2 else 0.0 for i in range(n)]
for t in pts[1:]:
    v=[((v[i]/2+v[i-1]/4+v[(i+1)%n]/4)-t*v[i])/(1-t) for i in range(n)]
assert max(abs(a-.5) for a in v)<1e-10

# P0-2: C_100, r=1, residual variance vs claimed min(d/(e r), mu_2 (1-g)^(2r))
n=100; mu=[2-2*math.cos(2*math.pi*j/n) for j in range(n)]
var=sum(t*(1-t/4)**2 for t in mu)/n; mu2=mu[1]
assert var>60*min(2/math.e, mu2*(1-mu2/4)**2)

# Positive check: exact joint-view pure DP on C_4, S={0}, every y_u public
M,eps=3,.7; q=math.exp(-eps); w=1/3
nb=[0.0]*M; p=(1-q)**w
for i in range(400): nb[i%M]+=p; p*=q*(i+w)/(i+1)
pe=[sum(nb[a]*nb[(a-d)%M] for a in range(M)) for d in range(M)]
E=[(0,1),(1,2),(2,3),(0,3)]
def view(x):
    D={}
    for z in itertools.product(range(M),repeat=4):
        o=[0]*4
        for (a,b),s in zip(E,z): o[a]+=s; o[b]-=s
        for e in itertools.product(range(M),repeat=4):
            k=(z[0],z[3],e[0])+tuple((x[i]+e[i]+o[i])%M for i in range(4))
            D[k]=D.get(k,0)+math.prod(pe[i] for i in e)
    return D
A,B=view([0,0,0,0]),view([0,0,1,0])
assert max(abs(math.log(A[k]/B[k])) for k in A)<=eps+1e-9
print("all reproducer checks pass")
```
