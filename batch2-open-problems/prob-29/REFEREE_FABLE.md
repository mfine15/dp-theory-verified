# Referee Report: Problem #29 (Private Online Classification & Continual-Release OCO)

**Date:** 2026-12-16
**Files audited (unmodified):** `SOLUTION.md` (sha256 `d5abf58c…a187a5`), `verify.py` (sha256 `06d2d055…1943cc`)

## Verdict: MAJOR REVISION

**The main proof holds.** Theorem 1 is correct after a one-line repair. Its Θ(log N) factor for the adaptive-adversary lower bound appears to be new.

**The paper cannot be accepted as written**, for four reasons:

1. **Theorem 4, billed as a "breakthrough", is a known rate.** It is the DP-FTRL bound of Kairouz et al. (ICML 2021). The paper it claims to "strictly beat" (AKLT24) lists that bound in its own Table 1.
2. **The polynomial gap Theorem 1 claims to close was already closed** by Li–Ye (`2610.29575`, NeurIPS 2026), Theorem 1.3. The submission cites that paper but misreports what it proves.
3. **Theorem 3b, and the T/ε part of open question 3, are superseded** by Theorem 1.2 of Li–Wang–Ye (`2510.00574`), which the submission also cites.
4. **Theorem 5b's proof has a real gap, and `verify.py` does not test its attack.** The code attacks the wrong round, where the exploited correlation is exactly zero. Replacing the attack with coin flips still prints PASS.

| Result | Correct? | Novel? |
|---|---|---|
| Lemmas 1.1, 1.2, 1.3 | Yes | Standard technique, clean execution |
| **Theorem 1** | Yes, after fixing one invalid conditioning step (P1-1) | **Partly.** New: linear log N factor, no 1/log T loss, weaker δ condition, explicit constants. Not new: the √T/ε rate |
| Corollary 1.1 (user-level) | Yes as a lower bound | "Tight" is unsupported (P1-2) |
| Theorem 2 (proper classification) | Yes | Short corollary of Theorem 1 |
| Theorem 3a (stochastic) | Upper bound yes, with repairs. "Matching" claim is false for arbitrary classes (P1-3) | Known epoch reduction plus a 2026 learner |
| Theorem 3b (oblivious) | Yes | **Superseded** (P0-3) |
| "Three-way separation" | **Not proved** (P1-4) | Oblivious vs. adaptive is AFKT23 |
| Theorem 4 (BN-OGD) | Yes | **Rate known since 2021** (P0-1) |
| Corollary 4.1 | Rate is right, but the sketch does not prove it (P1-5) | Minor |
| Theorem 5a | Yes | Corollary of Agarwal–Singh 2017, Thm 3.4 (P1-7) |
| Theorem 5b | **Proof incomplete** (P0-4); statement plausible and probably repairable | Algorithm-specific |

---

## P0: must fix before resubmission

### P0-1. Theorem 4 is the known DP-FTRL rate, and the "strict improvement" claim is false

**Claim:** BN-OGD's O(DG√T + DG·d^{1/4}√T·log^{1/4}(1/δ)/√ε) "strictly beats" AKLT24/AKST24 when εT < d^{3/2}. It is presented as a "breakthrough" that improves the state of the art.

**Prior work:**
- **Kairouz, McMahan, Song, Thakkar, Thakurta, Xu (ICML 2021, `2103.00039`), Theorem 5.1.** The normalized regret is O(L‖θ*‖(1/√n + √(p^{1/2} ln²(1/δ) ln(1/β)/(εn)))). Multiplying by n gives √T + d^{1/4}√T/√ε up to logs. It needs only Lipschitz convex losses, no smoothness, and is stated "against a fully adaptive adversary". `SOLUTION.md` never cites this paper.
- **AKLT24 (`2406.03620`), Table 1.** The prior-work entry for DP-OCO is `min{ d^{1/4}√T/√ε, √T + T^{1/3}√d/ε + T^{3/8}√d/ε^{3/4} }`, crediting [KMS+21].
- **AKST24 (`2312.11534`).** Its introduction and Table 1 also credit Õ(d^{1/4}√T/√ε) to Kairouz et al.

So the crossover at εT = d^{3/2} is a comparison between two published bounds. The "combined" min in §7, item 1 ("combining AKLT24 with our Theorem 4") is also already available.

**What survives:** removing the log T factor, explicit constants, and a short proof. The k-contribution version has noise σ ∝ k, which is what group privacy already gives for the rate.

**Fix:** Retitle it as a simple log-T-free proof of the DP-FTRL rate. Delete "breakthrough", "strictly improving the state of the art" and "strictly beats". Cite KMS+21 in the summary table, §1.2, §5 and §7.

### P0-2. The polynomial gap in Theorem 1 was already closed, and the prior result is misreported

**Li–Ye (`2610.29575`, NeurIPS 2026), Theorem 1.3 / C.6:** for N ≥ 2T, ε ≤ 1, δ ≤ 1/T³, every adaptively (ε,δ)-DP OPE algorithm has regret

> Ω(min(T, √T/(ε log T))), even when L* = 0.

`SOLUTION.md` §1.2 item 9 reports this only as "adaptive Ω̃(√T) even when L* = 0", dropping the 1/ε. Section 3 then says the polynomial gap over ε ∈ (1/√T, 1] is open and "we completely close this gap". The showcase example (ε = T^{-1/4}: T^{1/2} vs. T^{3/4}) is already settled, up to logs, by Li–Ye.

**Also omitted: AFKT23's own log N lower bound** (Theorem 11 in COLT, Theorem 6 in arXiv v3): Ω(√(T log d)/(ε log^{3/2} T)) for d = 2^{Θ(k log p)}, T = p/k, ε ≤ √(k/T)/(200ρ log T). Combined with Li–Ye's amplification lemma it plausibly extends to larger ε. That is my inference, not a published statement. The authors should address it.

**What is new in Theorem 1:**

| | Li–Ye Thm 1.3 | This paper, Thm 1 |
|---|---|---|
| Rate | √T/(ε log T) | √T·ln(N/64T)/ε |
| δ condition | ≤ T⁻³ | ≤ ε/(4√T) |
| N condition | ≥ 2T | ≥ 200T |
| Holds at L* = 0 | **Yes** | No (here L* ≈ T/2) |
| Constants | Asymptotic | Explicit |

The gain is a factor of about log(N/T)·log T. That is a worthwhile result: it pins down the N-dependence. It is not a polynomial improvement, and neither theorem dominates the other.

**Fix:** Compare against Li–Ye Thm 1.3 and AFKT23 Thm 11, not only Thm 9. Replace "completely close" with "determine the dependence on N, up to √log(1/δ), for N ≥ T^{1+Ω(1)}".

### P0-3. Theorem 3b is superseded by a paper the submission cites

**Li–Wang–Ye (`2510.00574`), Theorem 1.2 / Corollary E.13:**
- Oblivious: O(√(dT log T)) + Õ_d(T^{1/3}/ε^{2/3})
- Adaptive: Õ(d√T/ε) + Õ_d(T^{1/3}/ε^{2/3})

Consequences:
- **Theorem 3b's Õ_d(√(T/ε)) is never better in T and ε.** T^{1/3}/ε^{2/3} ≤ √(T/ε) whenever εT ≥ 1. At T = 10⁸, ε = 0.01, ignoring logs and d-factors, it is 1·10⁵ against 2·10⁴.
- **Open question 3 is largely answered.** It asks for √(d_L T) + poly(d_L)·T^{1/3}/ε^{2/3}. The T and ε dependence is known. Only the d-dependence remains: the known lower-order factor involves dual dimensions, so it is not poly(d_L) in general.
- **Open question 2 uses the wrong upper bound.** Li–Wang–Ye is quoted as "Õ_d(√T) for constant ε" (§1.1 and §7), but the paper gives explicit ε-dependence, Õ(d√T/ε), for improper learners. This helps the authors: it nearly matches Theorem 2's rate.

**Fix:** Delete Theorem 3b or demote it to a remark about the generic reduction. Rewrite §7, items 2 and 3.

### P0-4. Theorem 5b: gap in the proof, and the check tests the wrong attack

**(a) The code attacks the wrong round.** The text sets g at rounds t = 4m+2 from x_{4m+1} − x_{4m}. `verify.py` uses `t % 4 == 3`, i.e. round 4m+3, from x_{4m+2} − x_{4m+1}. Exact node accounting for the covariance between the attack statistic and the noise in the attacked iterate, in units of σ²:

| m | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| Text (t = 4m+2) | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| `verify.py` (t = 4m+3) | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

The fresh leaf it observes is dropped from the next prefix sum, so the coded adversary has no signal.

**(b) The check cannot fail for the right reason.** Two mutations, run on a copy:

| Attack used in check 6 | Result |
|---|---|
| As shipped | PASS (393.94) |
| Random ±1 signs | **PASS** (366.59) |
| g ≡ 0 (no attack) | **PASS** (393.94) |

The constant adversary, which is oblivious, carries the assertion alone. Only three values of η are tried, all ≤ 1/√T, although the theorem is for every η > 0.

**(c) The proof does not cover large η.** It claims dyadic regret Ω(T·min(1, ησ)) for all η, but the argument only covers rounds with |G_{4m}| ≤ 1/(2η) and never bounds how many there are. For η ≫ 1/√T the walk leaves that window. The iterates then saturate, x_{4m+1} − x_{4m} = 0, and sign(0) is undefined although the text requires g ∈ {−1,+1}. With the attack moved to the correct round and the code's tie rule sign(0) = +1:

| T, σ | η√(Tσ) | Claimed T·min(1,ησ) | Dyadic regret | Constant-adversary regret | Target √(Tσ) |
|---|---|---|---|---|---|
| 4096, 20 | 10 | 2862 | 59 | 31 | 286 |
| 16384, 3 | 3000 | 16384 | 8 | 4 | 222 |

Both adversaries fall well below the claimed bound, so the proof as written fails for this tie rule.

**(d) Probable repair.** Setting g = 0 on ties gave losses of 166–185 (T=4096, σ=20) and 666–767 (T=16384, σ=3) at large η, consistent with the claimed order. This is numerical evidence, not a proof. An occupation-time argument for |G| ≲ 1/η + σ is still needed.

**(e) Smaller slips:**
- A "fresh level-2 node" enters at 4m only for odd m. Trailing levels for m = 1..8 are 2,3,2,4,2,3,2,5.
- D is therefore not independent of G_{4m} for even m.
- The "− O(√T)" has the wrong sign: regret is Σg_t x_t **+** |G_T|.

**Fix:** Define ties, add the occupancy argument, correct the round index, and make the check fail when the attack is randomized.

---

## P1: significant errors and overclaims

### P1-1. Theorem 1, Step 3: Lemma 1.3 is applied under an invalid conditioning

The text applies Lemma 1.3 "conditioned on u, X_t". The lemma needs E[Z′] = 0, but with X_t fixed,

E[S′_t | u, X_t] = Σ_i E[q_i(X^{(−t)}) | u]·w(u_i)·(p_i − X_{t,i}) ≠ 0.

The mean vanishes only after averaging over X_t. The lemma is false without that hypothesis: take Z = Z′ = c with ε small and δ = 0.

**Repair (one line).** S_t and S′_t are (ε,δ)-indistinguishable for every fixed (u, X_{−t}, X_t, X′_t), and the mixing law is the same in both worlds. They are therefore (ε,δ)-indistinguishable unconditionally. Apply Lemma 1.3 once, unconditionally, with E[S′_t] = 0 and E[(S′_t)²] ≤ T/(72α²). All constants are unchanged.

The same repair is needed in Corollary 1.1. This is the only error I found in the Theorem 1 proof.

### P1-2. Corollary 1.1 is called "tight" with no upper bound

No matching user-level upper bound is given. The evident one, MWU with group privacy, is about k√(T log(1/δ))·log N/ε. That is a √k gap from the √(kT) lower bound. Holding an action fixed over a block does not obviously help, because the adaptive adversary sees it and punishes it, as the paper itself says after Theorem 3b. Remove "tight" or prove a matching bound.

### P1-3. Theorem 3a's "matching" lower bound is false for arbitrary classes

The theorem quantifies over **arbitrary** C and claims to match Ω(√(d_L T) + d_L/ε). That bound holds only for some classes, for example those with VC = Littlestone dimension. Thresholds on a domain of size 2^d have VC = 1 and Littlestone dimension about d. Their stochastic non-private regret is about √T, and their private sample complexity depends on log*|X|, not d. The bound should also read √(VC·T) rather than √(d_L·T).

Further repairs:
- **Wrong reduction cited.** Alon–Beimel–Moran–Stemmer Thm 2.4 takes a (1,δ)-DP learner and returns an (O(1),O(δ))-DP one, so it does not give the stated ε-dependence. The right source is Li–Wang–Ye (COLT 2025), *Private realizable-to-agnostic transformation with near-optimal sample complexity*, Thm 3.6, as used in Moran–Yan, Appendix B.
- **Comparator.** The proof bounds regret against the population-optimal c*. Regret against the best concept in hindsight needs an extra uniform-convergence term O(√(VC·T)). The rate is unaffected.

### P1-4. The "three-way separation" is not proved

- **Stochastic vs. oblivious:** only two upper bounds are compared. No oblivious lower bound exceeds the stochastic rate, and §7 item 1 says this is open.
- **Oblivious vs. adaptive:** the lower bound is for proper learners on a particular finite class, while the oblivious upper bound covers arbitrary classes and uses improper learners. For finite classes the separation does hold through OPE, but that is AFKT23's result.

Call it "upper bounds in three adversary models, plus a two-way separation for proper learners".

### P1-5. Corollary 4.1: the sketch does not give the stated bound

Using E‖ζ‖²_∞ = O(σ² log N) with B = Θ(σ), as written, gives N^{1/4}√T·log N/√ε. That is √log N worse than claimed. Optimizing B still leaves log^{3/4} N.

**Repair:** replace the ‖·‖_∞ step by the Gaussian moment generating function. Conditionally on the past, E[−η⁻¹ ln Σ_i p_i e^{−η(v_i+ζ_i)}] ≥ −η⁻¹ ln Σ_i p_i e^{−ηv_i} − ησ²/2. The noise then contributes σ², not σ² log N, and the stated bound follows.

### P1-6. "N = Ω(T) is mathematically unavoidable" is overstated

Corollary 4.1 beats √T/ε only when N ≪ 1/ε², up to logs. That forces N = Ω̃(T) only near ε ≈ T^{−1/2}. At constant ε it rules out nothing beyond polylogarithmic N. The N = 2 example shows only that N = 2 is too small. State it as: the condition N = Ω̃(1/ε²) is necessary, so no N = o(T/polylog T) condition can work uniformly over ε.

### P1-7. Theorem 5a follows from Agarwal–Singh 2017

Their Theorem 3.4 holds "for any noise distribution D". It bounds regret by the non-private FTRL term plus E[max_x⟨Z,x⟩ − min_x⟨Z,x⟩], using the same observation that one-shot and per-step noise have equal expected loss against an oblivious adversary. Gaussian tree noise on the ℓ₂ ball gives √T + √d·log T·√log(1/δ)/ε directly. Credit it.

Also, the Ω(√T + √d/ε) "fingerprinting lower bound" has no proof or citation, yet the table claims Θ̃. And 5a analyzes Tree+FTPL while 5b attacks Tree+FTRL. To exhibit a separation for one algorithm, use Agarwal–Singh's bound for FTRL on the oblivious side.

### P1-8. `verify.py` overstates what it verifies

The docstring says it verifies "every exact identity, tail inequality, constant bound, regime crossover". Exit code 0 in about 4 s, all six checks PASS, but:

| Check | Problem |
|---|---|
| 3 (Lemma 1.3) | One hand-picked family, labelled "extremal worst-case" |
| 4 (Theorem 1) | One seed, one algorithm. The bound is **negative** at two of four ε values (−1.52, −0.07). Non-private follow-the-leader also passes: mean regret 37.3 and 34.3 at ε = 0.4 and 0.02 over 6 seeds. An oracle that knows every p_i also clears the bound (minimum 7.0 vs. 4.36). Nothing here tests the role of privacy |
| 4 (Corollary 1.1) | Tautology: it checks √9 = 3 |
| 5 (Theorem 4) | One weak adversary; the bound is 15–20× above the measured regret. Privacy is untested. The crossover is compared with AKLT24 only, not KMS+21 |
| 6 (Theorem 5b) | Wrong round; passes with no attack (P0-4) |
| — | Theorems 2, 3a, 3b and Corollary 4.1 have no check at all |

---

## P2: minor

1. **Theorem 1, "in particular" display.** Ω(√(T log N) + …) exceeds T when ln N > T, which is impossible. Write min(T, √(T log N)).
2. **AFKT23 δ condition.** The adaptive lower bound needs δ ≤ 1/T³, not δ ≤ 1/T.
3. **AFKT23 numbering.** It is Theorem 9 in the COLT version but Theorem 4 in arXiv v3, where Theorem 9 is a quoted Steinke–Ullman result. Say which version is cited.
4. **AKST24 rate is misquoted** (§1.2 item 6, Theorem 4 discussion). It proves √d·T^{1/3}/ε plus √d·T^{3/8}/ε^{3/4}, not √d·T^{1/3}/ε^{2/3}. The ε^{2/3} rate is AKLT24's.
5. **Theorem 4, case 2.** The sum is (2+2√2) ≈ 4.83, not "= 4√2". The final bound still holds.
6. **Theorem 4, regret display.** The pathwise inequality drops the mean-zero term ⟨Σζ_j, x^{(1)}⟩. It is valid only in expectation.
7. **Theorem 4, privacy.** "Has the same privacy loss distribution as" should be "is dominated by".
8. **Upper bound credit.** Adaptive MWU with advanced composition should cite Jain–Thakurta (ICML 2014), as Li–Wang–Ye do.
9. **Novelty of Theorem 2.** Say plainly that it is the standard experts-to-finite-class embedding.
10. **Tone.** Remove "breakthrough", "razor-sharp" and the exclamation marks.

---

## Line-by-line re-derivation

**Lemma 1.1.** Correct. The boundary terms vanish, the sign of dp/du is right, and w(u) ≤ (1/16)/(2α·3/16) = 1/(6α).

**Lemma 1.2.** Correct. √(2π) < 2.51, (r+h)² < 0.459 < 1/2, and e^{−0.175}/10.04 ≈ 0.0836 > 1/16.

**Lemma 1.3.** Correct as stated. 20,000 random near-extremal (ε,δ) pairs gave no violations; the worst ratio to the bound was 0.975.

**Theorem 1.**
- Step 1: Pr[i ∈ G_emp] ≥ 2T/N, the Chernoff bound e^{−T/4}, and the existence of an unburned comparator are all correct.
- Step 2: q_i < 2, Σq_i² ≤ 2T, and the loss decomposition are correct. X_{t,i} is independent of (B_t, p_t) given u.
- Step 3: the adaptive-DP coupling is valid. The burned sets may differ between worlds, but they are computed from outputs, so the submitted pairs differ only at round t. The variance bound is correct. The conditioning is not (P1-1).
- Step 4: correct. 200,000 random (T, N, ε) triples gave no violations.

I tried to break the result through burned-set dependence, fractional p_t, q_i ∈ (1,2), and data-dependent choice of the differing round. None worked.

**Corollary 1.1.** The variance scales by k as claimed, and the bound follows with ε replaced by ε/√k.

**Theorem 2.** The Littlestone dimension is exactly d_L and the reduction preserves event-level adjacency. Correct, for proper learners only.

**Theorem 3b.** Amplification (ln(1+(e−1)/B), δ′/B) is right, the three laws are pairwise (1,δ′)-close, and B ≤ 3/ε. Correct but superseded.

**Theorem 4.** Privacy is correct: x^{(j)} is a function of the released prefix. The martingale and comparator terms are handled correctly. 200,000 random (T, d, σ) triples gave no violation of the final inequality (maximum ratio 0.57).

**Theorem 5a.** Jensen, the Hessian bound, Anderson's theorem and the Gamma-ratio bound for d ≥ 2 are correct. For d = 1, embedding into two dimensions works and should be written out.

**Theorem 5b.** Incomplete (P0-4).

---

## Citation audit

Checked against arXiv full texts or abstracts, or proceedings pages.

| Citation | Exists, title and authors | Attributed content |
|---|---|---|
| Golowich–Livni `2106.13513` | OK | OK (Thms 4.1, 4.2). NeurIPS 2021 confirmed via proceedings |
| Lyu `2510.00076` | OK | OK. Moran–Yan list it as STOC 2026 |
| Li–Wang–Ye `2510.00574` | OK | **Incomplete:** ε-dependence omitted (P0-3) |
| Sanyal `2610.06822` | OK | OK, but omits the conditions δ ≤ min{ε², 1/4} and T ≥ (d/ε)² |
| Moran–Yan `2610.23160` | OK | OK. Full bound: O((d log(d/(αεδ)) + log(1/β))/(αε)) |
| Guha Thakurta–Smith, NIPS 2013 | OK | Title and authors checked only |
| Agarwal–Singh `1701.07953` | OK | **Understated:** Thm 3.4 implies Theorem 5a |
| Jain et al. `2112.00828` | OK, ICML 2023 | OK. Their lower bounds already hold for non-adaptive streams; the adaptive model is used for upper bounds |
| AFKT23 `2210.13537` | OK, COLT 2023 | **Wrong δ condition; Thm 11 omitted** |
| Asi et al. `2302.14154` | OK, ICML 2023 | OK |
| AKST24 `2312.11534` | OK. Published at ICML 2024 with the added subtitle "Lower Regret without Smoothness Requirements" | **Wrong rate** (P2-4) |
| AKLT24 `2406.03620` | OK, NeurIPS 2024 | Rates OK; **its KMS+21 comparison is ignored** (P0-1) |
| Tracking the Best Expert `2503.09889` | OK, ICML 2025 | OK. The paper and PMLR list the authors as Asi, Raman, Saha |
| Li–Ye `2610.29575` | OK, **NeurIPS 2026** | **Materially misreported** (P0-2) |
| Alon–Beimel–Moran–Stemmer `2003.04509` | OK | **Does not support the use made of it** (P1-3) |
| Abernethy–Lee–Tewari 2014 | **Missing author:** Abernethy, Lee, **Sinha**, Tewari (COLT 2014) | OK |

Not checked against sources: Kaas–Buhrman 1980, Balle–Barthe–Gaboardi 2018, Denisov et al. 2022, Dong–Roth–Su 2022. The facts used from them are standard.

**Missing references:**
- Kairouz et al., ICML 2021, `2103.00039` (**essential**)
- Jain–Thakurta, ICML 2014 (adaptive OPE upper bound)
- Li–Wang–Ye, COLT 2025 (realizable-to-agnostic transformation)
- Li–Wang–Ye, *The Limits of Differential Privacy in Online Learning*, NeurIPS 2024, `2411.05483`
- Dmitriev–Szabó–Sanyal, COLT 2024, `2402.16778`
- Cohen–Lyu–Nelson–Sarlós–Stemmer, `2403.00028`
- Dharangutte–Sanyal, *New Lower Bounds for Private PAC Learning*, `2610.41980`. It shows VC and Littlestone dimension do not determine private sample complexity, which bears directly on P1-3
- Federated OPE separations, NeurIPS 2024, `2409.19092`

**Limits of the novelty search.** I found no earlier Ω(√T·log N/ε) adaptive lower bound, and no unconditional Ω̃(T^{1/3}/ε^{2/3}) oblivious lower bound. Web search can miss very recent preprints, so this is evidence of novelty, not proof.

---

## Prioritized fix list

| # | Priority | Action |
|---|---|---|
| 1 | P0 | Credit KMS+21 for Theorem 4's rate; withdraw "strictly beats" and "breakthrough" |
| 2 | P0 | State Li–Ye Thm 1.3 and AFKT23 Thm 11 correctly; re-scope Theorem 1 to the log N dependence |
| 3 | P0 | Remove or demote Theorem 3b; rewrite open questions 2 and 3 using Li–Wang–Ye Thm 1.2 |
| 4 | P0 | Complete the Theorem 5b proof (ties, occupancy); fix the round index and add a negative control in `verify.py` |
| 5 | P1 | Replace the conditional use of Lemma 1.3 by the unconditional one |
| 6 | P1 | Drop "tight" from Corollary 1.1, or prove a matching upper bound |
| 7 | P1 | Restrict Theorem 3a's lower bound to worst-case classes; use VC in the √T term; cite the right reduction |
| 8 | P1 | Retract "three-way separation" |
| 9 | P1 | Prove Corollary 4.1 via the Gaussian MGF; narrow the necessity claim to N = Ω̃(1/ε²) |
| 10 | P1 | Credit Agarwal–Singh for Theorem 5a; prove or cite the √d/ε lower bound |
| 11 | P1 | Correct the `verify.py` docstring; add non-private controls and multiple seeds |
| 12 | P2 | Items 1–10 in the P2 section |

**Recommended shape for resubmission:** a focused paper on Theorem 1, with Corollary 1.1 and Theorem 2 as consequences, placed against Li–Ye, AFKT23 Thm 11 and Li–Wang–Ye. That would be a clean, correct contribution that I would be glad to review again.
