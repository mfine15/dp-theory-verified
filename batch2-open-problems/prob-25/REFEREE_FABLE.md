# Referee Report: Batch-2 DP Open Problem #25 (Private Distribution Testing)

- **Audited:** `SOLUTION.md` (sha256 `9a687306…`) and `verify.py` (sha256 `39614fb9…`). Neither file was modified.
- **Date:** 2026-12-16

## 1. Verdict: **MAJOR REVISION**

The submission cannot be accepted as "three central gaps completely closed".

- **Theorem 1 is already published**, with the same statistic and the same Θ-bound, in a thesis the submission cites. Two other papers it cites also credit that thesis with the result.
- **Algorithms 2, 3 and 4 are wrong as written.** Algorithms 2 and 3 have Type-I error tending to 1/2 inside the claimed regime. Algorithm 4 violates the submission's own definition of pan-privacy, and its majority vote cannot amplify.
- **The robust-shuffle lower bound is claimed for a range of γ that the cited reduction does not cover.**

I do not recommend outright rejection. Every break I found has a short repair that I believe preserves the claimed rates. After repair, a real contribution remains (§7), and I found no prior paper containing it.

| Result | Correct as written? | Repairable? | New? |
|---|---|---|---|
| Thm 1 (equal-sample closeness) | **Yes** (small range slips) | – | **No**: Zhang 2021, Thm 7. Only fixed-n and the β-dependence are extra |
| Thm 2 (unequal-sample closeness) | **No**: Test A threshold; variance proof | Yes | Appears new |
| Thm 3 (independence) | **No**: Test A threshold; incomplete variance recursion | Yes | Appears new |
| Thm 4(1), k^{2/3} term, approx. DP | **Yes** | – | Appears new; explicitly open in CL22 and Cheu's survey |
| Thm 4(1), √k/(αε) term | **Yes** | – | **Mostly no**: short corollary of Cheu–Ullman Thm 3.1. The wider δ range is new |
| Thm 4(2) / 5(2), robust-shuffle LB | **No**: unproved for γ > 1/3, and the reduction cannot work for γ > 1/2 | Yes, by restricting γ | New for small constant γ |
| Thm 5(1), pan-private closeness UB | **No**: privacy and amplification both fail | Yes | Appears new |
| Thm 5(2), shuffle closeness UB | Under-specified | Yes | **Largely no**: CS24 Cor. 1.4 at ε₁=ε₂ |

---

## 2. P0 findings (must fix; each falsifies a stated claim)

### P0-1. Theorem 1 is not new, and the submission says the opposite of what its sources say

**Zhang, *Statistical Inference in the Differential Privacy Model*, `arXiv:2108.05000`, Theorem 7 (§3.4)** states

> S_CT(k,α,ε) = Θ( k^{1/2}/α² + k^{2/3}/α^{4/3} + 1/(αε) + k^{1/2}/(αε^{1/2}) + k^{1/3}/(α^{4/3}ε^{2/3}) ), "tight up to constant factors in all parameters".

- **Same statistic.** The thesis uses Σ_i |X_i−Y_i| + |X̃_i−Ỹ_i| − |X_i−X̃_i| − |Y_i−Ỹ_i|, which is exactly S₁, and it uses its constant sensitivity (Lemma 15).
- **Same lower-bound route.** It reduces from identity testing.
- **Flagged up front.** The arXiv comment field reads: "it has established the optimal sample complexity of differentially private closeness testing."
- **Canonne–Sun (`2309.06068`)** calls this "the (sample-optimal) closeness testing algorithm of [Zha21]", explains that it adds noise to the "low-sensitivity" DGKPP21 statistic, and marks the bound "tight [Zha21]" in Table 2.
- **Aliakbarpour et al. (COLT 2025, `2503.14709`)** says the tight closeness bound is "now known … [Zha21]" and reproduces it as Lemma 19.

All three papers are cited in the submission. These statements are therefore false:
- Table row 1A, "Prior best … poly gap 1/α" and "Completely Closed (Theorem 1)".
- §2 item 9, that earlier work used the statistic "without noting or exploiting its global sensitivity 4 for central DP".
- §2 item 12, "None closed the central-DP closeness … gaps".

**What remains of Theorem 1:** an explicit fixed-n McDiarmid proof, a self-contained lower bound, the β-dependent upper bound, and the sensitivity constant. The thesis states Δ ≤ 2; under replacement the true value is 4.

**Fix:** retitle Theorem 1 as a known result with a simplified proof, and remove it from the list of resolved gaps.

### P0-2. Algorithm 4 is not pan-private, so Theorem 5's upper-bound proof fails

§3.1 requires the **joint** view (S_τ, Y) to be ε-DP. Algorithm 4 adds Laplace noise **only at initialization** and outputs a deterministic function of the final state. The proof shows that S_τ alone is DP and then calls Y "post-processing of the final state". That ignores elements arriving **after** the intrusion. Given S_τ, the adversary already knows the noise, so Y is an unnoised function of the later data.

**Explicit violation.** Intrude at τ = n−1. Let E = {s : Y(s+e_a)=1, Y(s+e_b)=0}. Then Pr[(S_τ,Y) ∈ E×{1}] = Pr[S_τ∈E] > 0 when x_n=a, and it is **0** when x_n=b. Pure ε-DP fails for every finite ε.

**Approximate DP fails too.** I simulated one repetition with the literal constants (B=2, ε=1, C₀=144, τ=10√2) and counts of 32 per stream (n=128). The mass of E is **0.102**, so δ ≥ 0.10 is needed, against 1/n ≈ 0.008.

This is the standard trap that Amin–Joseph–Mao avoid. They add noise "both before and after the stream", and say the second addition "is for the privacy of the final output".

**Fix:** add fresh, independent Lap(2/ε) to every bucket after the stream ends. A change at t ≤ τ is covered by the initial noise, and one at t > τ by the final noise. Then σ² becomes 32/ε², and the denominator-tail constants must be rederived. The rate is unchanged.

### P0-3. Test A in Theorems 2 and 3 has Type-I error → 1/2 in the claimed regime

Both proofs run Algorithm 1 verbatim as Test A, with

τ = (9/160)·min( nα, n²α²/(k+√(2kn)) ),

and Theorem 2 asserts "Test A rejects with probability ≤ 0.1" under H₀. Theorem 1 guarantees that only when n ≳ **k^{2/3}/α^{4/3}**. The results are interesting precisely where that fails:

- **Theorem 2:** n₂ may be as small as √k/α² (for n₁ ≥ k). Then τ ≈ C²/α² stays bounded as k grows, while SD(S₁) ≈ √n ≈ √C·k^{1/4}/α whenever P has constant mass on a few bins.
- **Theorem 3:** Algorithm 1 is run on [k₁k₂], which needs n ≳ (k₁k₂)^{2/3}/α^{4/3}, but only k₁^{2/3}k₂^{1/3}/α^{4/3} samples are available. The H₀ proof never mentions Test A's Type-I error.

Measured Type-I error of Test A under H₀ (α=1/4, ε=1, sample size = C × the sum of **all** stated terms):

| Instance | C=1 | C=10 | C=100 | C=100 with the fix below |
|---|---|---|---|---|
| Thm 2: k=10¹², half the mass on 50 bins | 0.503 | 0.495 | 0.408 | 0.000 |
| Thm 2: k=10¹⁸ | 0.500 | 0.497 | **0.497** | 0.000 |
| Thm 3: k₁=k₂=10⁷, half of each marginal on 5 symbols | 0.499 | 0.499 | **0.447** | 0.000 |
| Thm 3: k₁=k₂=10⁹ | 0.491 | 0.497 | **0.497** | 0.000 |

No universal constant C works, because τ/SD → 0 as k → ∞.

**Fix (one line):** use τ_A = c·min( nα, n^{3/2}α²/√k ), with k₁k₂ in place of k for Theorem 3.
- Under H₀ this needs only n ≳ 1/α² + √k/α² + 1/(αε) + k^{1/3}/(α^{4/3}ε^{2/3}), all of which are available.
- Under H₁ it is still below E[S₁] in the only two cases assigned to Test A: the "big" case, where E[S₁] ≳ nα, and the dense case n ≳ k.

### P0-4. Majority voting in Algorithm 4 cannot amplify the H₁ success probability

The proof obtains hash success with probability "≥ c_h > 0", then says majority voting boosts "from constant > 1/2". Nothing shows c_h > 1/2. AJM20's version of the hashing lemma gives probability **1/954**.

It is false in general. If P−Q is supported on two symbols and B=2, they collide with probability exactly 1/2, and the signal vanishes. This includes **k=2**, where B=2 and [2] is randomly hashed to [2].

Simulation of the literal r=15 majority with literal constants, at α=1/4:

| Instance | Per-repetition rejection | Power after majority of 15 |
|---|---|---|
| k=2, ε=1, m=10⁴ | 0.499 | 0.498 |
| k=2, ε=1, m=10⁸ | 0.499 | **0.495** |
| k=1000, ε=0.001 (so B=2), m=10⁹ | 0.499 | 0.517 |

More samples do not help.

**Fix:** set c_pan so that each repetition's false-positive rate is well below c_h (for example c_h/8), reject when the fraction of rejecting repetitions exceeds about c_h/2, and take r = O(1/c_h) with a suitable constant. The constant in the Markov bound on ΣD_b must also be chosen relative to c_h. Skip hashing when B=k.

### P0-5. The robust-shuffle lower bound is claimed for γ it does not cover, and rests on a wrong citation

- **Wrong theorem.** "Theorem 3.2 of Balcer–Cheu–Joseph–Mao" is a *modular-sum protocol* (attributed there to other work). The conversion is **Lemma 4.9** for uniformity, generalized as **Theorem 2.6 of Cheu–Ullman**.
- **Wrong content.** Lemma 4.9 assumes robustness at **γ=1/3**, outputs an algorithm on n/3 users, and dilutes the distance: a shuffle α-tester gives a pan-private **(9/2)α**-tester with error 1/2 on the far side. It does not say "any γ-robust protocol on n users gives a pan-private algorithm for γn users". The lower-bound range must become roughly α ≤ 1/18 (or the dilution must be redone), and it must tolerate an advantage of only 1/6.
- **Wrong range.** The reduction needs at least γn dummy users *before* the stream and at least γn *after* it, so it cannot work for γ > 1/2. "Honest fraction γ = Ω(1)" includes γ=1, which is ordinary non-robust shuffle privacy. Theorem 4(2) as stated would therefore settle the problem that the submission's own Residual Direction 2 calls open.

**Fix:** state the result for protocols robust at γ ≤ 1/3, or prove a version for fixed γ < 1/2, and track the loss in α.

---

## 3. P1 findings (serious gaps in proof, credit or evidence)

**P1-1. The √k/(αε) pan-private lower bound follows from Cheu–Ullman (STOC 2021, `2009.08000`).** Their Theorem 3.1 says any (ε,δ)-pan-private algorithm distinguishing U^n from P_V^n needs n ≥ Ω(1/(ε‖{P_v}‖_{∞→2})) when δ·log(|V|/δ) ≪ ε²‖·‖². For Paninski's family,

‖·‖²_{∞→2} = sup_f (4α²/k²) Σ_j (f(2j−1)−f(2j))² ≤ 8α²/k,

so n = Ω(√k/(αε)) immediately. For pure DP this already closes the AJM20 gap. Their proof is also a hybrid over prefix and suffix using the DP of the state. The submission cites the paper with no description at all. What is new is the δ range: their condition needs δ ≲ ε²α²/k² up to logs, against δ ≤ c/n here. The claim "Closing AJM20's gap" must be re-credited.

**P1-2. Theorem 2's H₁ variance proof has a false step and inconsistent constants.**
- The bound f(a)²/(1+a/c₀)² ≤ f(r)²(1+r/c₀)/(1+a/c₀)³ "for all a ≥ 0" is **reversed for a > r**, because f(a)√(1+a/c₀) is non-decreasing. Numerically LHS/RHS = 5.1 at (r,a)=(1,640), λ=50, μ=200.
- The next display contains an unexplained extra factor of 1/4. The Lemma D route gives 3/c₀, not 3/(4c₀).
- Even the claimed value 24/256 ≈ 0.094 gives a Chebyshev failure bound of 4 × 0.094 ≈ 0.38, not 0.1. The text then switches to c₀=384 in a parenthesis, while Algorithm 2 fixes c₀=64.
- **Fix:** bound the a > r part separately (it contributes at most f(r)²/(16c₀)) and set c₀ ≈ 2048 everywhere. Sensitivity does not depend on c₀. The true variance looks far smaller (max Var/f² ≈ 0.001 in the small-count limit at c₀=64), so this is a proof defect, not a failure of Test B.

**P1-3. Theorem 3's "exact bootstrapping" does not close as written.** Applying Poincaré to a single row sum H_i also perturbs every column denominator, which produces terms of the form (C/c₀)·Σ_{ij} E[T_ij²]. These are not bounded by Σ Var(H_i) + Σ Var(K_j), since the T_ij are signed, and the submission omits them. The cross term ψ·Δw₁·Δw₂ is also dropped from the first Poincaré display. **Fix:** add a third level, Σ_{ij} Var(T_ij). It closes by the same use of Lemma D plus Σ(E T_ij)² ≤ (E H)², which holds because E T_ij ≥ 0. Then fix one value of c₀; the text uses 1024 and later "scales c₀ by 4".

**P1-4. Lemma D is false as stated, and the proof contains drafting residue.** It is claimed for every γ > 0. Counterexample: v=1, γ=100, Λ=1 gives LHS = **36.8** and RHS = **4.47**. The proof itself says "gives for γΛ>0? Wait — check γ>1 …". The lemma is correct for γ ≤ 1, which is all that is used. **Fix:** assume γ ∈ (0,1] and delete the aside.

**P1-5. `verify.py` does not test the algorithms in the paper.** See §5.

**P1-6. The shuffle protocol in Theorem 5(2) is under-specified and largely known.**
- Users in sub-stream s add dummies only to their own histogram. If sub-streams are assigned by identity and the dropouts empty the rest of sub-stream s, the remaining user is protected only by Poi(μ/m) noise per bucket, which is essentially nothing. Either all users must add dummies to all histograms, or the sub-stream must be chosen by a private coin, with a proof.
- At equal privacy, CS24 Corollary 1.4 already gives a public-coin shuffle closeness tester with the same three terms (the informal statement suppresses logs).

**P1-7. "Optimal high-prob β" is not proved.** Only the non-private β-dependence is known to be optimal (DGKPP21). No β-dependent private lower bound appears. Say "upper bound", or prove it.

---

## 4. P2 findings (correct and move on)

1. **Constant slip in Theorem 2.** With Δ_i = (m₂/2)|p_i−q_i|, the total is only ≥ m₂α, so "Σ_big ≥ m₂α or Σ_small ≥ m₂α" is not exhaustive. Use m₂α/2. Theorems 1 and 3 have it right.
2. **α ranges.** Theorem 1 claims α ≤ 1/2, but Lemma E is proved for α ≤ 1/4, and for odd k the bias kα/(k−1) gives negative probabilities at α=1/2. The executive summary says α ≤ 1/4.
3. **Theorem 3's hard instance is not shown to be α-far.** The factor-3 triangle inequality gives only (2/3)α. The instance is nevertheless α-far. Testing against the ±1 block pattern gives TV ≥ ½(4α − ‖u‖₁‖v‖₁), where u, v are the within-pair marginal differences of Q₁, Q₂. If TV < α then ‖u‖₁,‖v‖₁ < 2α, so TV > 2α−2α² ≥ α, a contradiction.
4. **Truncation.** Conditioning on 𝓔 does *not* leave independent Poissons. Use a coupling with the untruncated process. The bound 5e^{−m₂/8} also fails for M_A when m₁=min(n₁/2,k) is small: at k=2, Pr[Poi(1)>2] = 0.08.
5. **The AJM20 gap is misquoted.** It is not k^{1/6} for all ε < α/√k. The ratio is min(α^{1/3}/(k^{1/6}ε^{1/3}), √k), reaching **√k** for ε ≤ α/k².
6. **ASZ18 is misdescribed.** Its closeness bounds do not contain k^{2/3}/(α^{4/3}ε^{2/3}). They are Θ(k^{2/3}/α^{4/3}+√k/(α√ε)) in the sparse regime and O(√k/α²+1/(α²ε)) otherwise.
7. **"Main open problem" of BCJM20.** The paper only remarks that Lemma 4.9 "would also apply to an approximate pan-private lower bound". Cite instead the explicit questions in Canonne–Lyu (concluding questions) and Cheu's survey (`2107.11839`).
8. **Identity testing "for any known Q"** must mean worst-case Q. For a point mass the rate is far smaller.
9. **δ ≤ c/n is circular** when n is the quantity being bounded. State it as: no tester with n below the bound and δ ≤ c/n exists.
10. **Lemma E's binomial mode bound** cites Stirling/Berry–Esseen loosely. Use the standard max pmf ≤ 1/√(2e·n·p(1−p)), which suffices for s ≥ 3.
11. **Missing references:** Cheu–Yan (`2112.10032`, pure-DP robust shuffle uniformity with k^{2/3}), Cheu's survey, Kim–Schrab (`2310.19043`, DP two-sample and independence permutation tests), and Du–Dwork–Tankala–Zhang (`2604.10819`, 2026, private independence verification *with a prover*). Also note that `1905.11947` now carries an author notice of an error in one algorithm.
12. **Tone.** Remove "!" and "Completely Closed" from the theorem table.

---

## 5. Audit of `verify.py`

**It runs.** Exit 0, all 8 suites pass in about 4 s. With 12 alternative seed sets it passed 12/12, so the result is not seed-picked.

**But it does not validate the algorithms as specified:**

| Component | Paper | `verify.py` |
|---|---|---|
| Rejection threshold (all four) | fixed formulas | **oracle**: ½ × the empirical H₁ mean |
| Alg. 2 noise | Lap(10/ε) | Lap(5/ε) |
| Alg. 3 noise; c₀ | Lap(12/ε); 1024 | Lap(6/ε); 64 |
| Alg. 4 C₀; B; repetitions | 144; formula gives 54 on this instance; 15 | 16; hard-coded 8; median of 3 |
| Test A inside Algs. 2 and 3; the "either rejects" rule | required | **never run** (hides P0-3) |
| Joint privacy of (S_τ, Y) | required | **never tested** (hides P0-2) |

- **Literal thresholds.** Running Algorithm 1 with its *stated* τ on the script's own three instances gives Type-I error **0.52, 0.47 and 0.42**. This is not an asymptotic error, since those n are below what the proof's constants need, but it contradicts §9's "live Monte Carlo performance of Algorithms 1–4".
- **Untested.** The Key Lemma, Lemma D and both Theorem 4 lower bounds have no test, so "validates every lemma" is false.
- **Stale comment.** "H_uneq global sensitivity ≤ 2 (… actually ≤ 1.0!)" contradicts the script's own output of 3.92.

**Independent sensitivity attack** (hill-climbing over datasets, all single-sample replacements):

| Statistic | Largest found | Claimed |
|---|---|---|
| S₁ | **4** (attained) | 4 |
| H_uneq, c₀=64 | 3.94 | 5 |
| H_prod, c₀=64 / 1024 | 3.93 / 3.99 | 6 |

No counterexample. The hand proofs (2·2.39 = 4.78 and 2·2.78 = 5.56) are correct.

---

## 6. What I re-derived and found correct

- **Lemma A.** The identity 2Σ(F−G)², the derivative formula, the |T| count and the constant 9/40 all check.
- **Lemma B.** The sorted-tuple case analysis and the factorization of P₊−P₋ are exact, including ties.
- **Lemma C.** I rechecked the E[Nφ_t] formula, the generating functions, the Parseval integrand, all three pointwise cases and the final constant 6. All correct. This is the most delicate lemma, and it holds.
- **Lemma E.** Correct for α ≤ 1/4 (see P2-10 for the citation).
- **Theorem 1.** ΔS₁ ≤ 4; McDiarmid exponent t²/(32n); E[S₁] ≥ 2τ; the six-term inversion; the coupling and group-privacy lower bound. For the k^{1/3} term when n* ≤ k, add one sentence noting that sample complexity is monotone.
- **Theorem 2.** ΔH_uneq; the H₀ variance O(m₂²/m₁); the H₁ mean; the first variance term; the lower bounds.
- **Theorem 3.** ΔH_prod; the single-cell swap giving zero covariances under H₀ (an elegant step); the H₀ variance 1/(ρ₁ρ₂); the H₁ mean; the application of Lemma D to H_i.
- **Theorem 4, Key Lemma.** Inequality (⋆), the hybrid telescoping, the group-privacy step that needs no independence between D_t and X⁺, the tail bound with d₀=⌈2/ε⌉, and the self-bounding inequality for V_r are all correct.
- **Theorem 4, lower bounds.** The KL chain rule and the hybrid argument are correct, and the stated side conditions on rαε/k and δ follow as claimed.
- **Theorem 5.** Given a correct privacy mechanism and vote, the moment bound E[(v/D)²] ≤ 10, the signal bound and the three regimes for B are correct.

---

## 7. Literature audit (through December 2026)

**Every cited arXiv ID resolves to the stated paper, with matching authors and title.** Venues marked † were also confirmed on the publisher's site or Crossref.

| Cited work | Status |
|---|---|
| Acharya–Sun–Zhang `1707.05128` (NeurIPS 2018) | OK; content misdescribed (P2-6) |
| Acharya–Sun–Zhang `2004.06830` (ALT 2021†) | OK |
| Zhang thesis `2108.05000` | ID and title OK; **main relevant theorem ignored (P0-1)** |
| Aliakbarpour–Diakonikolas–Rubinfeld `1707.05497` (ICML 2018†) | OK; arXiv title says "Closeness", ICML title says "Equivalence" |
| Aliakbarpour–Diakonikolas–Kane–Rubinfeld (NeurIPS 2019†) | OK; Thms 3.6 and 3.7 quoted correctly |
| Canonne–Kamath–McMillan–Smith–Ullman `1811.11148` (STOC 2019†) | OK |
| Canonne–Kamath–McMillan–Ullman–Zakynthinou `1905.11947` (NeurIPS 2020†) | OK; has an erratum notice |
| Amin–Joseph–Mao `1911.01452` (COLT 2020†) | OK; gap misquoted (P2-5) |
| Balcer–Cheu–Joseph–Mao `2004.09481` (SODA 2021†) | OK; **wrong theorem cited (P0-5)** |
| Cheu–Ullman `2009.08000` (STOC 2021†) | OK; **key theorem not credited (P1-1)** |
| Diakonikolas et al. `2009.06540` (STOC 2021†) | OK |
| Canonne–Sun `2204.12640` (2022) | OK |
| Canonne–Lyu `2108.08987` (SOSA 2022†) | OK |
| Canonne–Sun `2309.06068` (ITCS 2024†) | OK; **credits Zhang with Theorem 1 (P0-1)** |
| Aliakbarpour–Burudgunte–Canonne–Rubinfeld `2503.14709` (COLT 2025†) | OK; **credits Zhang with Theorem 1 (P0-1)** |
| Liu et al. `2503.18721`; Canonne–Gentle–Singhal `2510.18379` (2025) | OK |

The non-private lower-bound sources (Chan et al. 2014, Bhattacharya–Valiant 2015, Diakonikolas–Kane 2016) are cited without full titles. I did not check those separately.

**Has 2024–2026 work closed the remaining claims?** I searched the web and arXiv listings for private closeness, independence, uniformity, identity, pan-private and shuffle testing.

- **Equal-sample closeness:** closed in 2021 (P0-1).
- **Unequal-sample closeness:** no prior solution found. CS24 §1.2 says that extending the low-sensitivity tester to unequal samples is "much trickier than expected" and that flattening leads to "vacuous" bounds. A repaired Theorem 2 addresses exactly that obstacle and should quote it.
- **Independence:** no prior solution found. `2604.10819` concerns verification with a prover, a different model.
- **Approximate pan-private uniformity, k^{2/3} term:** no prior solution found. CL22 and Cheu's survey both list it as open.
- **Limits:** absence from these searches is not proof of novelty. A theorem in an unindexed thesis or an ECCC-only note could have been missed.

---

## 8. Prioritized fix list

**P0**
1. Credit Zhang 2021 for Theorem 1; rewrite the title claim, table row 1A, and §2 items 1, 9 and 12.
2. Add end-of-stream noise to Algorithm 4 and prove joint privacy of (S_τ, Y).
3. Replace Test A's threshold in Algorithms 2 and 3 by c·min(nα, n^{3/2}α²/√k), and prove its Type-I bound.
4. Replace majority voting in Algorithm 4 by a calibrated threshold vote.
5. Restrict the robust-shuffle lower bounds to γ ≤ 1/3 (or a proved γ < 1/2), cite BCJM Lemma 4.9 / Cheu–Ullman Theorem 2.6, and track the α loss.

**P1**
1. Credit Cheu–Ullman Theorem 3.1 for √k/(αε); claim only the improved δ range.
2. Repair Theorem 2's variance step and use a single value of c₀.
3. Add the T_ij level to Theorem 3's variance recursion.
4. Restrict Lemma D to γ ≤ 1 and delete "Wait — check".
5. Make `verify.py` run the literal algorithms (thresholds, noise, constants, Test A) on heavy-bin nulls, and add a joint-view pan-privacy check.
6. Specify the robust shuffle protocol fully; compare with CS24 Corollary 1.4.
7. Drop "optimal" for the β-dependence.

**P2:** the twelve items in §4.

**Suggested repositioning.** Lead with (a) unequal-sample closeness and independence with constant-sensitivity flattening, and (b) the k^{2/3} approximate pan-private lower bound with δ up to c/n. Present Theorem 1 as a warm-up.

---

## Appendix: minimal reproductions (NumPy)

```python
import numpy as np, math
rng = np.random.default_rng(0)
psi = lambda a,b,c,d: abs(a-c)+abs(b-d)-abs(a-b)-abs(c-d)

# P0-3: Type-I error of Test A (Thm 2). P=Q, half the mass on 50 bins. Light bins are omitted;
# they contribute lower-order variance here.
k, a, eps, T, C = 1e18, .25, 1., 20000, 100
n1 = 2*k
n2 = C*(k/(a*a*n1**.5)+k**.5/a**2+k**.5/(a*eps**.5)+k**(1/3)/(a**(4/3)*eps**(2/3))+1/(a*eps))
n  = n2/2
S  = psi(*rng.poisson(n*.5/50,(4,T,50)).astype(float)).sum(1) + rng.laplace(0,8/eps,T)
print(np.mean(S >= 9/160*min(n*a, n*n*a*a/(k+math.sqrt(2*k*n)))))   # ~0.50  (as written)
print(np.mean(S >= 9/160*min(n*a, n**1.5*a*a/math.sqrt(k))))        # ~0.00  (repaired)

# P0-2: given S_{n-1}, the last element alone flips Y (Alg. 4, one repetition, B=2, eps=1)
T, c = 400000, 32
L = lambda: rng.laplace(0,2,(T,2))
X1, Y1 = np.array([c-1,0])+L(), np.array([0,c])+L()
X2, Y2 = np.array([c,0])+L(),   np.array([0,c])+L()
D  = np.maximum(0, L()+L()) + 144
Yo = lambda e: ((X1+np.array(e)-Y1)*(X2-Y2)/D).sum(1) >= 10*2**.5
print(np.mean(Yo([1,0]) & ~Yo([0,1])))   # ~0.10 under x_n=a; the same event has probability 0 under x_n=b

# P1-4: Lemma D fails at v=1, gamma=100, Lambda=1
p = [math.exp(-1)/math.factorial(j) for j in range(60)]
print(100*sum(q/(1+100*j)**3 for j,q in enumerate(p)), 12*sum(q/(1+100*j) for j,q in enumerate(p)))  # 36.8 > 4.47
```
