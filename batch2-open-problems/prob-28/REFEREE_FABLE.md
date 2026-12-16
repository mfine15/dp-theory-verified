# Referee Report: Batch-2 DP Open Problem #28 (Non-Euclidean & Matrix DP-SCO)

**Verdict: MAJOR REVISION.** Audited 2026-12-16. `SOLUTION.md` (sha256 `8b62c27a…`) and `verify.py` (`7e99b4dd…`) were not modified.

## 1. Bottom line

The mathematical core is better than I expected. I tried to break Theorem 1 and could not. Theorem 2 and the Theorem 3 Huber argument are also correct, up to missing citations and repairable gaps. The document still cannot be accepted, for three reasons.

1. **Theorem 4 is false as stated.** The prescribed `mu_p` adds an `n^{-1/p}` bias in the regime `n >= d`, the only regime where its Table 2 row applies.
2. **Theorem 5's algorithm is wrong as stated.** Step 4 defines a different `r*` from the one the proof uses. With the stated `r*` the mechanism never beats `min{1, d^{1-1/p}/E'}` polynomially, so the advertised "barrier break" does not happen. `verify.py` hides this because it codes the proof's formula.
3. **Novelty is materially misattributed.** The claimed low-dimensional extension of Voitovych et al. is already in their Theorem 2.8. The Euclidean pure-DP rate and the "k cancels" stability argument are also prior work, and two of the key papers are never cited.

Both false statements have one-line repairs, which I checked. The repaired results look correct and interesting. "Substantially Resolved" is still too strong, because a polynomial gap remains for general convex losses when `p > 2`.

| Item | As written | After repair |
|---|---|---|
| Lemma 3.1 | Correct (cosmetic slips) | - |
| Lemma 3.2 | Correct, constant 1 confirmed | - |
| Lemma 3.3 | Correct, but known (de Klerk–Laurent) | cite |
| **Theorem 1** (pure DP upper bound) | **Correct** | - |
| Theorem 1, poly-time remark | **Wrong** (bias and privacy budget) | easy |
| Theorem 2 (packing) | Correct; proof contains abandoned false starts | easy |
| Table 1, "exact" | True, but non-private `sqrt(kappa)` lower bound is unproved and uncited | proof in P1-1 |
| Lemma 5.1 | Correct | - |
| **Theorem 3**, main bounds | **Correct** | - |
| Theorem 3, `sqrt(log 1/delta)` strengthening | **Not proved** | needs an argument |
| Corollary 5.2 | Correct only through its second construction | easy |
| **Theorem 4** | **False as stated** | one-line fix |
| Lemma 6.1 | Correct | - |
| **Theorem 5** | **False as stated** (wrong `r*`) | one-line fix |
| Corollary 6.2(1), linear | Upper bound OK after the Theorem 5 fix; matching lower bound not proved for linear losses | proof in P1-2 |
| Corollary 6.2(2), general convex | Rate OK after the Theorem 5 fix; table omits the better known bound | easy |

## 2. P0 findings (block acceptance)

### P0-1. Theorem 4 is false as stated

The theorem sets `mu_p = max{n^{-1/p}, B}` with `B = d^{1-1/p} ln(1/delta)^{1/p}/(eps n)`, for all `n`. Proof step 3 then pays `mu_p/p >= n^{-1/p}/p`. The claimed non-private term is `min{d^{1/2-1/p}/sqrt(n), n^{-1/p}}`, which for `n >= d` is the first branch. That branch is smaller than `n^{-1/p}` by the unbounded factor `(n/d)^{1/2-1/p}`. "Summing the three terms" therefore does not give the claim.

This is a failure of the mechanism, not only of the proof:

- Take the deterministic loss `f(x) = -gamma x_1` with `gamma = mu_p 2^{-(p-1)}`.
- For large `n` the regularized objective is minimized near `x_1 = 1/2`.
- The Gibbs excess `d/k = O(B) = O_d(1/n)` is far below `mu_p`, so the output concentrates there.
- The excess risk is `Omega_p(n^{-1/p})`, against a claimed `O_d(n^{-1/2})`.

Exact quadrature at `d = 1`, `eps = 1`, `delta = 1e-6`, showing excess divided by the claimed rate:

| p | n=1e6 | n=1e9 | n=1e12 | n=1e15 | repaired, n=1e15 |
|---|---|---|---|---|---|
| 3 | 1.37 | 4.08 | 12.6 | 39.7 | ~0 |
| 4 | 2.06 | 11.2 | 62.6 | 352 | ~0 |
| 6 | 1.63 | 15.7 | 156 | 1560 | ~0 |

The ratio diverges, so no universal constant exists.

**Fix.** Set `mu_p := max{1[n<d] n^{-1/p}, B}`. Privacy does not change, because `Lambda` does not depend on `mu_p`. The bound `d/k <= B/c_0` still holds, and the `mu_2` branch controls generalization for `n >= d`. State the same correction in the Schatten remark.

**Consequences to state:**

- For `eps <= 1`, the Table 2 condition `E >= d` forces `n >= d`. The advertised "recovering `n^{-1/p}` when `n < d`" is therefore vacuous in that row.
- The real gain over BGN21/GLLST23 is only `sqrt(log 1/delta) -> (log 1/delta)^{1/p}`. That gain is worthwhile, but it should be described that way.
- The stability constant 4 is wrong. The argument gives `(p 2^p)^{1/(p-1)}`, which is 4.90 at `p = 3` and tends to 8 as `p -> 2`. Use 8.

### P0-2. Theorem 5, step 4 uses the wrong threshold radius

- **Algorithm:** `r* = ( E' w^{1/p} / (d_1^{1/q} w_op) )^{2/q}`.
- **Proof, step 3:** `(r*)^{1/2} = (E')^{1/q} w^{1/p} / (d_1^{1/q} w_op)`.

In the algorithm the exponent `1/q` has been applied to the whole fraction instead of to `E'` alone. Ignoring logs, for vectors:

- Stated: `r* = (E'/d^{1/q})^{2/q}`.
- Correct: `r* = (E'/d)^{2/q}`.

With the stated value the unthresholded body has noise error `(d^{1/q}/E')^{2/p}` when `E' < d^{1-1/p}`, **which exceeds 1**. When `E' >= d^{1-1/p}` it gives `r* = 1`, which is the plain Gaussian mechanism. The stated algorithm therefore gives no polynomial improvement anywhere.

Exponents of `d` in the body error (polylogs dropped):

| p | E' | stated r* | proof r* | claimed | plain Gaussian |
|---|---|---|---|---|---|
| 4 | d^0.55 | **+0.100** | -0.025 | -0.025 | +0.200 |
| 4 | d^0.75 | **0.000** | -0.125 | -0.125 | 0.000 |
| 4 | d^0.90 | **-0.150** | -0.200 | -0.200 | -0.150 |
| 6 | d^0.65 | **+0.061** | -0.050 | -0.050 | +0.183 |

Simulation using Theorem 5's own noise and threshold constants, on a 1-sparse input:

| p, d, n | stated r* | proof r* |
|---|---|---|
| 6, 16384, 1e4 | 2.48 | 0.89 |
| 4, 1e6, 2e5 | 3.06 | 0.59 |
| 4, 1e6, 6e5 | 1.77 | 0.34 |

Outputting 0 has error at most 1, so the stated mechanism is worse than doing nothing in all three.

**Fix.**

- Vectors: `r* = (E'/d)^{2/q} w^{2/p}`.
- Matrices: `r* = (E'/(d_1 sqrt(d_2)))^{2/q}`.
- Clip both to `[d_1^{-1/q}, 1]`.

**Related defects in the same theorem:**

- The vector line in the proof has a third version, `w^{2/(pq)}`; its own display implies `w^{2/p}`. The difference is polylogarithmic.
- `r*` is not dyadic, so the bucket with `r_{b+1} < r* < r_b` overlaps the body `[0, r*]`. Entries in `(r_{b+1}, r*]` are assigned twice. Round `r*` to the grid, or start the head grid at `r*`.
- With `beta = d^{-2} n^{-2}`, `w` contains `log n`, but the stated bound contains only `log d`. For small `eps`, `n` is not polynomial in `d`. Choose `beta = poly(1/d)` and bound the failure event, or write `log(dn)`.

### P0-3. False novelty claim about Voitovych et al.

Corollary 5.2 says the work extends their lower bound "to the low-dimensional regime `eps n > d` via `s = 1` + padding". Theorem 2.8 of arXiv:2502.17384 already states, for `p in [2, inf)`, `eps <= 1` and `delta <= c/n`:

> `alpha >= c · min{ (d/(eps^2 n^2))^{1/p}, d^{1-1/p}/(eps n), 1 }`

That is exactly the privacy part of the claimed vector bound. Their paper also credits the `d^{1-1/p}/(eps n)` branch to Corollary 4 of Arora–Bassily–Guzmán–Menart–Ullah (NeurIPS 2022), which is not cited here.

**Fix.** Present the vector result as a short alternative proof. Claim only the rectangular Schatten extension as new.

### P0-4. Pure-DP prior art is missing or misdescribed

The contribution list presents Theorem 1 as the resolution of pure-DP SCO, and the literature table says no earlier work gives pure-DP SCO rates. Three corrections are needed.

- **Ganesh–Thakurta–Upadhyay (COLT 2023, arXiv:2204.01585), Theorem 4.1. Not cited.** They give an `eps`-DP regularized Gibbs sampler with population risk `O(L||C||_2 (1/sqrt(n) + d/(eps n)))` and no log factor. The Euclidean row of Table 1 was therefore already known. Lowy (arXiv:2604.06492) also describes uniform-Lipschitz pure-DP SCO as known up to logs, citing Asi–Levy–Duchi (arXiv:2108.02391), GTU23 and BST14.
- **Gopi–Lee–Liu (arXiv:2203.00263), Theorem 6.7. Not cited.** They prove `W_2(pi_D, pi_D') <= G/(n mu)` for **any** `k`, by KL plus transportation. This is the `p = 2` case of "the factor k cancels identically".
- **GLLST23 (arXiv:2207.08347), Corollary 1.** They prove the same k-free stability bound in an arbitrary norm. The paper is cited, but the source table does not mention this.

What I believe is new in Theorem 1:

- The `p`-uniformly convex version, giving `n^{-1/p}` with a constant uniform in `p`.
- Combining it with the range-based pure-DP bound to cover every `l_p` and Schatten-`p` ball.

That is a clean result, and it should be claimed at that size.

## 3. P1 findings (required)

**P1-1. Table 1 relies on an unproved non-private lower bound.** "Exact" for `p in (1,2)` needs `Omega(sqrt(kappa_{p,d}/n))`. Theorem 2 simply adds `M_non-priv`, and Theorem 3 says the term "follows immediately". BGN21's table lists only `1/sqrt(n)` for `1 < p < 2`. The claim is true. A proof:

- Let `m = min{d, ceil(e^q)}`, and use linear losses with gradients in `{±m^{-1/q}}^m`.
- Then `m^{-1/q} >= 1/(2e)`.
- Since `B_1 ⊂ B_p`, the signed-experts lower bound gives `Omega(min{1, sqrt(log m / n)})`, which is the claimed rate.

For `p > 2`, cite Agarwal et al. (2012) or Nemirovski–Yudin. For matrices, also say that taking the diagonal is a Schatten contraction (pinching). Without that, the diagonal embedding does not handle non-diagonal outputs.

**P1-2. "Exact for linear losses" is not proved.** The lower bounds in Theorem 3 and Corollary 5.2 use Huber and absolute-value losses. They do not bound the linear subclass, so "matched for linear losses" does not follow. It is true, by this argument:

- Take `f = -s^{-1/q}<I⊙S, x>` and `W = d^{1/p} x_hat`.
- For `p >= 2`, `||W||_2 <= sqrt(d)`.
- Then `2E<W,P> >= d - 2(d/s)^{1/p} d·alpha`.
- Lemma 5.1 with `sigma <= sqrt(s)` gives the same bound.

I checked this numerically: `2E<W,P> = 36.80`, `sum E Z_i = 36.82`, lower bound `34.45`. The matrix version works with `W = d_1^{1/p} sqrt(d_2) X_hat`. Add it; Corollary 6.2(1) depends on it.

**P1-3. The `sqrt(log 1/delta)` strengthening in Theorem 3(1) is not proved.** "Steinke–Ullman yields" skips three steps.

- Their theorem concerns **empirical** marginals on **worst-case** datasets. An SCO learner is only guaranteed accurate on i.i.d. data. The usual bootstrap reduction can lose the very `log(1/delta)` factor being claimed; BGN21 notes such a loss.
- For `d_1 > 100`, the spectral clipping is harmless only for product data with `||P||_op <= 10 sqrt(d_2)`. Worst-case sign matrices can have operator norm `sqrt(d_1 d_2)`, and clipping then destroys the signal. A black-box reduction fails.
- The published range is `2^{-Omega(n)} <= delta <= 1/n^{1+Omega(1)}`, not `2^{-Omega(d)}` as the source table states.

Either redo the Steinke–Ullman argument for this distribution, or drop `iota*_delta` to 1 in Table 2.

**P1-4. The polynomial-time pure-DP remark is wrong in three ways.**

- Smoothing at the fixed radius `R/(8D)` allows a bias of up to `LR/(8D)`, which does not vanish with `n`. For `D = 10`, `eps = 1`, that allowance is 12 times the target rate at `n = 1e6` and 125 times at `n = 1e8`. "The same optimal rate" is not established.
- Halving `k` gives `eps/2`, and a sampler with infinity-distance `eta = eps/2` adds `2·eta = eps`. The total is `1.5 eps`, not `eps`.
- Smoothing is unnecessary. Mangoubi–Vishnoi require only Lipschitzness.

**Fix.** Drop the smoothing, keep `k = eps n/(8LR)`, and take `eta = min{1, eps/4}`. Nonnegativity of the excess then costs only a factor `e^eta`. Their detailed theorem is for polytopes and they omit details for general bodies (Remark 2.3). Bassily–Smith–Thakurta's grid walk covers convex bodies in polynomial time. Section 8 repeats the claim and needs the same fix.

**P1-5. Corollary 5.2, "Setting `d_2 = 1`", is invalid.** Theorem 3 assumes `d_1 <= d_2`. A `d x 1` matrix has one singular value, so its Schatten-`p` norm is `l_2`, not `l_p`. The parenthetical separable loss does work; I re-derived it. Make it the proof. It does not cover `Delta_d`, because its minimizer has negative coordinates. Add the standard lift `x = u^+ - u^-` from `Delta_{2m}` onto `B_1^m`.

**P1-6. Table 2 understates the known upper bound and misreports Gap B.** The mid-regime row for general SCO lists only `(d/E^2)^{1/(3p)}` up to `E = d`. The known Euclidean bound `d^{1-1/p}/E` is strictly better for `E > d^c`, where `c = (1-4/(3p))/(1-2/(3p))`:

| p | c | Euclidean bound trivial below |
|---|---|---|
| 3 | 0.714 | d^0.667 |
| 4 | 0.800 | d^0.750 |
| 6 | 0.875 | d^0.833 |

Report the minimum of the two, in the vector and Schatten rows, and restate Gap B accordingly. The new algorithm helps only in `sqrt(d) << E << d^c`.

**P1-7. The description of GLLST23 is wrong.** The table says they cover Schatten-`p` for `p in [1,2]` and implies nothing for `p > 2`. Their Corollary 5(3) covers `p >= 2`, with SCO risk of order `m^{1/2-1/p}(1/sqrt(n) + sqrt(d_1 d_2 log(1/delta))/(eps n))`, where `m` is the smaller dimension. Two claims must be scaled back:

- The Schatten low-dimensional upper bound is theirs.
- A `log` of the smaller dimension at `p = 1` is also already in Corollary 5(2), where `d_1 > d_2` and the factor is `sqrt(log d_2)`. The contrast with `ln(d_1 + d_2)` is not a new contribution over that paper.

**P1-8. Theorem 2's proof is not in publishable form.** It contains "Wait: to avoid…", an inequality described as "false in that direction", and two abandoned approaches. Keep only the final argument, which is correct for `D >= 4`. The `D <= 3` case is asserted; write it out. With two points the success probability must exceed a constant above 1/2 (3/4, say), so the risk threshold must change.

## 4. P2 findings (should fix)

1. **Verdict wording.** "Exact Matching Rates Closed Across All…" conflicts with Gaps A and B. Suggested: "pure DP resolved for all `l_p`/Schatten-`p` balls; linear losses resolved up to polylogs for `p > 2`; general convex `p > 2` improved, polynomial gap open".
2. **Linear SCO formula.** The summary display omits the non-private term `min{d^{1/2-1/p}/sqrt(n), n^{-1/p}}`. That term dominates for `n >> d/eps^2`, so the display is right for empirical mean estimation but not for SCO.
3. **"Exact" labels.** Low-dimensional approximate-DP rows have a `delta` gap between the bounds. Say "exact up to `delta`-dependence".
4. **Lemma 3.2.** The statement carries a spurious `(p/q)^{1/p}` factor, while the proof finds constant 1. Remove trailing "…" expressions, "1!!" and "EXACT CONSTANT".
5. **Lemma 3.3.** Cite Kalai–Vempala (2006) for linear functions and de Klerk–Laurent (arXiv:1703.00744, Corollary 3.3) for convex functions.
6. **Bias bound in Theorem 3.** The displayed Frobenius bound on `Delta_G` is missing a factor of up to `sqrt(d_1/s)`. The exponential slack absorbs it.
7. **Padding step.** When `gamma n < 1`, "effective sample size `Theta(gamma n)`" is not meaningful. Apply Lemma 5.1 directly with mask probability `gamma s/d_1`, using `E|Z~| <= gamma C sqrt(s d_2)`, not the weaker `sqrt(gamma)` second-moment bound.
8. **Simplex.** Theorem 1 assumes `0 in X`, which fails for `Delta_d`. The same `k` works because the privacy bound needs only diameter `<= 2R`. Say so.
9. **Small-dimension constant.** `kappa_{2,d} = 2` is false for `d <= 3`, where `ln(2d) < 2`.
10. **Proofs left as remarks.** The Schatten low-dimensional bound and the `p in [1,2]` approximate-DP bound support four Table 2 rows but have no proof. Prove them or cite GLLST23.

## 5. Line-by-line record

**Theorem 1: survived.**

- *Privacy.* The density ratio is at most `exp(k · osc)`, with oscillation at most `4LR/n`. Correct for every `eps`.
- *Stability.* KL is at most `(2kL/n) W_1`. Lemma 3.2 with `kappa = c_r k mu` gives `W_1^p <= KL/(2 c_r k mu)`. Both `k` and the factor 2 cancel, leaving `W_1^{p-1} <= L/(c_r mu n)`.
- *Optimization.* Both terms equal `(Phi_r L^p/(c_r n))^{1/p}`, and the `l_p` constant is exactly 4.
- *`p = infinity`.* The text correctly falls back on the Euclidean regularizer.

Randomized attack in `d = 1`: 6000 instances, `p` from 2 to 40, `eps` from 0.1 to 200, `n` as small as 1. Every ratio must be at most 1.

| Quantity | Worst ratio |
|---|---|
| log density ratio / eps | 0.992 |
| W_1 / bound | 0.879 |
| Gibbs gap · k / D | 1.000 |
| MGF / bound | 0.646 |

**Theorem 2.** The volume bound, disjointness, averaging over `v` and Markov step are all correct. It holds for `eps >> 1`.

**Lemma 5.1.** The score identity, integration by parts, and `sinh(eps)` constant are correct. Cross terms vanish conditionally on the mask, so row-correlated masks are allowed.

**Theorem 3.**

- Lipschitzness, clipping rank, the minimizer and the contraction `F(Y) <= F(X)` are all correct.
- In 4000 random trials the quadratic identity held to 2e-15 and the contraction was never violated beyond rounding (1e-16).
- The numerical chain `1/3 - 1/8 - 0.08 >= 0.12` is right, and the three choices of `s` give the stated exponents.

**Theorem 4.** The Rényi computation, `c_0 = 17^{-2}` and `d/k <= B/c_0` are correct. Only `mu_p` and the constant 4 fail.

**Lemma 6.1 and Theorem 5.** The proximal inequality, sensitivities, zCDP sum and the 1/2 exponent identity are correct. The failure is confined to step 4's `r*` and the bucket overlap.

**Corollary 6.2(2).** Batches are disjoint, so `x_t` is independent of batch `t` and the full budget per batch is valid. `T^3 = E^2/D` gives exponent `1/(3p)`, and the ERM variant gives `1/(2p)`. Both are correct once Theorem 5 is repaired.

## 6. Audit of `verify.py`

It runs in about 1.3 s, and all 6 suites pass. The pass does not support the document's main claims.

- **It does not test Theorem 5 as written.** It uses `(E/d)^{2/q} w^{2/(pq)}`, not step 4's formula. It also uses a different bucket grid, different noise constants, and a threshold `1.5 sigma w` instead of `2 c_op sigma w`. A faithful implementation fails its own assertion `err < 1` (error 2.48 on its 1-sparse case).
- **It does not test Theorem 4's risk.** Only the privacy conversion is checked, so P0-1 goes undetected.
- **It does not test Theorem 1 or Theorem 2.** There is no check of a density ratio, `W_1` stability, Gibbs risk or packing. The "stability constant" assertion is an algebraic identity.
- **Suite 6 compares formulas with themselves.** It checks continuity of the claimed rates, not their truth.
- **Useful parts.** The uniform convexity, fingerprinting identity, Huber and soft-threshold checks are real tests of their lemmas.

Add a Theorem 4 risk test with growing `n`, a Theorem 5 test that uses the stated parameters, and a quadrature test of Theorem 1.

## 7. Citation audit

I checked every arXiv ID in the source table against the arXiv API. All IDs, titles and author lists match.

| Citation | Status |
|---|---|
| Asi–Feldman–Koren–Talwar, 2103.01516 (ICML 2021) | OK. Their stated lower bound loses `log d`; the table shows it log-free |
| Bassily–Guzmán–Nandi, 2103.01278 (COLT 2021) | OK |
| Kulkarni–Lee–Liu, 2103.15352 (NeurIPS 2021 Spotlight) | OK. Published title is "Private Non-smooth ERM and SCO in Subquadratic Steps" |
| Bassily–Guzmán–Menart, 2107.05585 (NeurIPS 2021) | ID, title, authors OK; venue not independently checked |
| Mangoubi–Vishnoi, 2111.04089 (NeurIPS 2022) | OK; misapplied, see P1-4 |
| Han et al., 2206.08111 | OK; add venue: extended version of an ICML 2022 paper |
| Gopi et al., 2207.08347 (SODA 2023) | OK; content misdescribed, see P1-7 |
| Gopi et al., 2302.06085 (COLT 2023) | OK. v3 corrects an error and weakens the main result by a quadratic factor; cite v3 |
| Su–Zhao–Wang, 2303.18047 | OK; add venue (PMLR v216, UAI 2023) and the 2026 journal version |
| Steinke–Ullman, 1501.06095 | OK; `delta` range misquoted, see P1-3 |
| Voitovych et al., 2502.17384 (NeurIPS 2025 Spotlight) | OK; content misdescribed, see P0-3 |

Not verified: the theorem numbers quoted from Ball–Carlen–Lieb (1994). I could not access the text. "Theorem 2" is cited for the McCarthy inequality; check it, or cite McCarthy (1967) alone.

**Missing references**

| Paper | Why it matters |
|---|---|
| Ganesh–Thakurta–Upadhyay, 2204.01585 | Euclidean pure-DP SCO rate (P0-4) |
| Gopi–Lee–Liu, 2203.00263 | k-free Gibbs stability (P0-4) |
| Arora–Bassily–Guzmán–Menart–Ullah, NeurIPS 2022 | Low-dimensional `p > 2` lower bound |
| Lee–Liu–Lu, 2105.13637 | Earlier lower bound in this setting, per Voitovych et al. |
| Agarwal et al. 2012; Nemirovski–Yudin | Non-private lower bounds |
| Asi–Levy–Duchi, 2108.02391 | Pure-DP SCO |
| Bassily–Smith–Thakurta 2014; Hardt–Talwar 2010 | Pure-DP packing, exponential and K-norm mechanisms |
| de Klerk–Laurent, 1703.00744 | Lemma 3.3 |
| Lowy, 2604.06492 | 2026 pure-DP SCO with heavy tails (Euclidean) |
| d'Orsi–Novikov, 2510.26717; d'Orsi–Novikov–McKelvie, 2612.11336 (7 Dec 2026) | Pure-DP matrix release in all Schatten norms under nuclear-norm adjacency; closely related to linear losses on Schatten balls |

**Priority check.** I searched through December 2026 and found no paper that already gives:

- the pure-DP rates for all `l_p` and Schatten-`p` balls;
- the rectangular Schatten lower bound for `p > 2`;
- the `(d/E^2)^{1/p}` mean-estimation upper bound.

This is absence of evidence from a limited search. The `l_q` mean-estimation claim in particular should be checked against the general-norm and factorization literature before priority is asserted.

## 8. Prioritized fix list

| Priority | Action |
|---|---|
| P0-1 | Theorem 4: `mu_p := max{1[n<d] n^{-1/p}, B}`; stability constant 8 |
| P0-2 | Theorem 5: correct `r*`, remove bucket overlap, fix `log n` in `w` |
| P0-3 | Withdraw the "extends to low-dimensional regime" claim |
| P0-4 | Cite GTU23 and GLL22; narrow Theorem 1's novelty |
| P1-1 | Prove or cite the non-private lower bounds, with pinching |
| P1-2 | Add the linear-loss lower bound |
| P1-3 | Prove or drop the `log(1/delta)` lower bound |
| P1-4 | Rewrite the polynomial-time remark |
| P1-5 | Replace "setting `d_2 = 1`"; add the simplex lift |
| P1-6 | Take the minimum with the Euclidean bound; restate Gap B |
| P1-7 | Correct the GLLST23 description and dependent claims |
| P1-8 | Clean up Theorem 2's proof; write out `D <= 3` |
| P2 | Items 1–10 in Section 4; add the `verify.py` tests in Section 6 |

**Path to acceptance.** None of these fixes needs a new idea, with the possible exception of P1-3, which can be dropped. With P0 and P1 addressed I would expect to recommend acceptance or minor revision.
