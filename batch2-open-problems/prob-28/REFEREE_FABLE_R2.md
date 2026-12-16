# Round-2 Referee Report: Batch-2 DP Open Problem #28 (Non-Euclidean & Matrix DP-SCO)

**Verdict: MINOR REVISION.** Every Round-1 P0 and P1 is resolved, and no theorem, proposition or corollary statement was found false. What remains is a short list of text fixes (Section 3). Four of them correct statements that are wrong in print. None needs a new idea, and no Round 3 is needed once they are made.

Audited 2026-12-16. `SOLUTION.md` (`082dfcaa…`), `verify.py` (`954d0437…`), `REVISION_NOTES.md` (`7db7a613…`) and `REFEREE_FABLE.md` (`8a471fc3…`) were not modified; hashes match before and after.

## 1. Status of Round-1 findings

| Finding | Status | Basis |
|---|---|---|
| P0-1 Theorem 4 `mu_p`, constant 8 | **Resolved** | Proof re-derived; independent quadrature to `n = 1e15` |
| P0-2 Theorem 5 `r*`, buckets, `log n` | **Resolved** | Proof re-derived; independent implementation, vectors and matrices |
| P0-3 Voitovych et al. | **Resolved** | Theorem 2.8 text re-read; attribution matches |
| P0-4 Pure-DP prior art | **Resolved** | GTU23, GLL22, GLLST23 credited; novelty narrowed |
| P1-1 Non-private bounds, pinching | **Resolved** | Lemma 3.4 checked line by line |
| P1-2 Linear-loss lower bound | **Resolved** | Proposition 5.3 correct; one wrong constant (R2-2) |
| P1-3 `sqrt(log 1/delta)` lower bound | **Resolved** | Dropped everywhere, including Table 2 |
| P1-4 Poly-time pure DP | **Resolved, one new gap** | Budget and bias correct; simplex regularizer fails the sampler's hypothesis (R2-4) |
| P1-5 Corollary 5.2, simplex lift | **Resolved** | Separable proof and lift both correct |
| P1-6 Table 2 minimum, Gap B | **Resolved** | `c(p) = (3p-4)/(3p-2)` correct; tables, summary and Section 8 agree |
| P1-7 GLLST23 description | **Resolved** | Content right; corollary part number wrong (R2-5) |
| P1-8 Theorem 2 proof | **Resolved** | Both cases correct; simplex constants not spelled out (R2-7) |
| P2 items 1-10 | **Resolved** | - |

## 2. What was checked

### Theorem 4 (P0-1)

The Rényi step, `c_0 = 17^{-2}`, the stability constant `(p 2^p)^{1/(p-1)} <= 8`, `d/k <= B/c_0` and the total `298` all re-derive. With `1[n<d]` in place, the `n >= d` branch pays only `B/p` for the `l_p` regularizer.

Independent quadrature at `d = 1`, taking the supremum over 300 log-spaced slopes from 1e-17 to 1. Entries are excess risk divided by claimed rate, for `eps = 1`, `delta = 1e-6`:

| p | version | n=1e3 | n=1e6 | n=1e9 | n=1e12 | n=1e15 |
|---|---|---|---|---|---|---|
| 3 | old | 3.54 | 1.70 | 4.90 | 15.0 | **47.1** |
| 3 | repaired | 17.0 | 0.826 | 0.249 | 0.25 | 0.25 |
| 4 | old | 4.15 | 3.52 | 18.9 | 106 | **592** |
| 4 | repaired | 15.0 | 0.693 | 0.249 | 0.25 | 0.25 |
| 6 | old | 5.19 | 6.83 | 67 | 670 | **6700** |
| 6 | repaired | 12.9 | 0.587 | 0.249 | 0.25 | 0.25 |

- The old version diverges. The repaired one settles at 0.25.
- Over `p` from 2.05 to 100 and `(eps, delta)` in {(1, 1e-6), (0.1, 1e-20), (1, 1e-300)}, the worst repaired ratio was 21.5, at `n = 1e3`. The theorem allows 300.
- With random ±1 data (binomial mixture), the worst ratio was 3.5 for `n` from 10 to 1e4.
- Limit of the test: it covers `n >= d` only. At feasible sizes the constant 300 makes the bound trivial for `n < d`, so that branch rests on the proof.

### Theorem 5 (P0-2)

The text now has one `r*`, and Step 2 equals the proof's crossover exactly. I re-derived the sensitivity, zCDP total, body and head errors, the `1/2` exponent identity, the transition `d w^{-q/p} <= E' < d`, and the failure-event bound. With `beta = d_1^{-2}`, no `log n` enters `w`.

Vectors, `d = 2^20`. "Worst" is the largest error over seven sparsity levels and one mixed dataset. "Core" is `(d/E'^2)^{1/p} w^{(2-q)/p}`, the claimed rate without its leading log:

| p | E' | worst | core | old `r*` | plain Gaussian |
|---|---|---|---|---|---|
| 4 | d^0.6 | 0.831 | 0.728 | 3.27 | 1.74 |
| 4 | d^0.7 | 0.326 | 0.364 | 1.63 | 0.435 |
| 4 | d^0.8 | 0.159 | 0.182 | 0.436 | **0.109** |
| 6 | d^0.6 | 0.971 | 0.851 | 3.20 | 5.04 |
| 6 | d^0.7 | 0.466 | 0.536 | 2.01 | 1.26 |
| 6 | d^0.8 | 0.286 | 0.338 | 1.26 | 0.315 |

- Over all 20 vector settings (`p` = 3, 4, 6, 10), worst/core lies between 0.52 and 1.75.
- Over 9 matrix settings (96x160, 120x120, 120x200), worst/core lies between 0.94 and 1.72.
- Buckets reconstruct every input exactly, and `K_head <= B` held in 60,000 random parameter draws.
- Analytically, `max(Err_A, Err_B)` divided by the smaller of the two claimed branches is at most 1.000 for vectors and 1.82 for matrices.
- The gain is asymptotic. At `d = 2^20` the plain Gaussian still wins at `p = 3` throughout, and at `p = 4` from about `d^0.8`, because of the polylog factors. This is consistent with the theorem, but a sentence saying so would help readers.

### Lemma 3.4 and Proposition 5.3 (P1-1, P1-2)

- **Lemma 3.4(1).** The choice of `m`, overlap count `2^p <= 4`, KL bound and `a <= 3/4` are correct. The best of five learners tried had risk 6.9 to 7.9 times the claimed floor.
- **Lemma 3.4(2).** The Hölder/concavity step and Assouad constant are correct. Simulated majority-vote sign error was at least 0.36, against the required 0.25.
- **Lemma 3.4(3).** The worst pinching ratio in 20,000 random matrices was 1.000.
- **Proposition 5.3(1).** Correct, including `||W||_2 <= sqrt(d)` and the constant 25.
- **Proposition 5.3(2).** Correct apart from R2-2. I simulated the literal construction in four settings, including `d_1 = 110` and `gamma n = 0.8`. `2E<W,P>` and `sum E[Z_i]` agreed to within 0.004 (in units of `d_1 d_2`), and the clipping never activated.

### Other P1 items

- **Theorem 1 and the poly-time remark.** On intervals not containing 0, 6000 random instances gave a worst log-ratio of `0.965 eps` and a worst `W_1` ratio of 0.648. `eps/2 + 2 eta <= eps` is correct.
- **Corollary 5.2.** The population loss, coordinatewise clipping, `sigma_1 = sqrt(s)`, `B_max = 2d` and simplex surjection are correct.
- **Attributions.** Voitovych et al. Theorem 2.8 matches the quoted bound and range. Arora et al. (arXiv:2205.03014) Corollary 4 contains the `d^{(p-1)/p}/(n eps)` branch. Gopi–Lee–Liu Theorem 6.7 is as described. For Ganesh–Thakurta–Upadhyay, the rate was confirmed this round from extracted text only; the theorem was not re-read verbatim.

## 3. Remaining corrections

### Required (wrong as printed)

**R2-1. Theorem 3, middle regime (line 312): `s` can exceed `d_1`.** The text claims `s = floor(c_1 d_1^2 d_2 / (2 (eps n)^2))` lies in `[1, d_1]`. At the lower edge `eps n = (c_2/2) sqrt(d_1 d_2)` it is about `2 d_1`, so the construction is undefined for `eps n` below `(c_2/sqrt(2)) sqrt(d_1 d_2)`. Corollary 5.2 and Proposition 5.3 reuse this choice.
*Fix:* `s := min{d_1, floor(...)}`. The contradiction and the rate are unchanged.

**R2-2. Proposition 5.3(2) (line 350): the constant `1/100` is false.** The stated assumptions leave `1/45 - 1/200 - 1/100 = 0.0072`, which is less than `0.01`.
*Fix:* replace `1/100` on the left of the final inequality by `1/150`. Only `c_1'` changes.

**R2-3. Theorem 1, simplex corollary (line 221): the constant 4 does not follow.** With `c_r = 1/8` and `Phi_r = ln d`, the theorem gives `2 sqrt(8 ln d / n) = 4 sqrt(2) sqrt(ln d / n)`.
*Fix:* write `4 sqrt(2) L`.

**R2-4. Poly-time claim on `Delta_d` (lines 231 and 506).** The sampler of Mangoubi–Vishnoi needs a Lipschitz potential. The simplex mechanism uses negative entropy, whose gradient `1 + ln(d x_j)` is unbounded at the boundary.
*Fix:* for the polynomial-time version on `Delta_d`, use `r_{1,d}` from Lemma 3.1(1) restricted to the simplex. It has `c_r = 1/8`, `Phi_r = (e^2/2) ln(2d)` and is Lipschitz, so the rate is unchanged up to constants.

### Recommended

**R2-5. GLLST23 part number (lines 20, 60, 104, 105, 391).** Their Corollary 5(2) is the `p = 1` case; `1 < p <= 2` is part (1). Cite "Corollary 5(1)-(2)" for the range `[1, 2]`.

**R2-6. Asi–Levy–Duchi description (line 55).** The paper concerns adaptivity to function difficulty and growth, with pure- and approximate-DP rates. "Adapted-geometry" is wrong.

**R2-7. Theorem 2, simplex case (line 243).** The bound on `k_0` and the choice of `gamma` are written only for `|V| >= 2^D >= 16`. State that `ln(|V|/4) >= c d` for `d >= 8`. It is true: the Gilbert–Varshamov count gives at least `0.045 d` for every `d` from 8 to 399.

**R2-8. Table 2 preamble (line 95).** The replacement rule for `eps >> 1` is asserted without proof, while Theorems 3 and 5 assume `eps <= 1`. Mark it as a remark about upper bounds, or delete it.

**R2-9. Wording.**
- Theorem 5, Step 4: state the fallback as "output 0 if `E' < sqrt(d_1 d_2)`". The current rule refers to a bound with an unspecified constant.
- Lemma 3.4(3): `diag(sigma, 0)` is a contraction, not unitary. Either say so, or use `d_2` independent signs on the right.

## 4. `verify.py`

`python3 verify.py` exits 0 in about 6 s, with all 6 suites passing. It now tests the repaired claims. Its Theorem 5 code matches Steps 1-4 of the text, and the Theorem 4 risk test is real.

I introduced seven errors into a scratch copy:

| Error introduced | Detected? |
|---|---|
| Theorem 4 with the old `mu_p` | Yes |
| Theorem 5 with the old `r*` | Yes |
| Overlapping buckets | Yes |
| Poly-time `eta = eps/2` | Yes |
| Theorem 1 with `k` 2.1 times too large | Yes |
| Theorem 1 with `k` 1.5 times too large | **No** |
| Theorem 5 with `w^{2/(pq)}` in the simulation | No (polylog-size change) |

The missed Theorem 1 case matters. The pair labelled "extremal" is symmetric, so it reaches only `0.5 eps`, and a privacy overspend of up to 2x goes unnoticed. Adding a pair whose base loss pushes the mass to one endpoint would reach nearly `eps`. The Theorem 2 coupling checks remain algebraic identities, not tests of the argument.

## 5. Recommendation

Accept after R2-1 to R2-4 are corrected. R2-5 to R2-9 and the stronger privacy test are advisable but do not affect correctness. The current verdict line in `SOLUTION.md` is accurate: pure DP is resolved, linear losses are resolved up to polylogs, and a polynomial gap remains for general convex losses with `p > 2`.
