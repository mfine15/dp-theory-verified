# Referee report: Batch-2 DP Open Problem #32

**Reviewed:** `SOLUTION.md` (sha256 `a6e46c20…`) and `verify.py` (sha256 `f12fadc0…`). Neither was modified.
**Date:** 2026-12-16. Line references (L…) are to `SOLUTION.md`.

## Verdict: REJECT in its current form

The two main pure-DP mechanisms are correct; I tried to break both and could not. The submission fails for three other reasons.

1. **Part 1 is not new, and the nearest prior work is missing or under-described.** The headline bound of Thms 1.1–1.2 is Theorem 3.4 of Li–Wang–Ye (ICML 2024). Thm 1.3 is the separation of Feldman–Xiao (COLT 2014), on the same class with the same name, and that paper is never cited.
2. **The approximate-DP half of Part 2 is not proved.** The "self-contained" PTR mechanism of §2.4 outputs ⊥ on every dataset, except with probability O(δ). The cited papers do not state the claimed rate. The linear-in-d GLM claim rests only on the broken mechanism.
3. **At least one headline theorem is false as stated.** The "trivial risk" threshold in Thm 2.2(3) has the wrong dependence on Γ.

"Solved", "complete, airtight" and "exact" must go. A correct and possibly publishable core remains: Thm 2.1(1)–(2), Thm 2.4(1), and a repaired Thm 2.3. It should be resubmitted as a pure-DP regression/GLM note.

| Result | Correct? | New? |
|---|---|---|
| Lemmas 1.1, 1.2 | Yes | No (boosting of representations is in Beimel–Nissim–Stemmer) |
| Thm 1.1, privacy | **Yes, exact pure ε-DP** | Mechanism is a variant of known ones |
| Thm 1.1, sample complexity | Yes, after filling one missing step (P1-1) | **No**; weaker than a corollary of a paper it cites |
| Thm 1.2 | Statement true for constants bounded away from 1/2; item 2 of the proof is wrong (P1-2) | No |
| Thm 1.3, LINE_p | Combinatorics right; learner's privacy accounting wrong (P1-3) | **No** (Feldman–Xiao 2014) |
| Thm 1.3, LINE_ℚ | True, but **not proved**; the sketch fails (P1-4) | Possibly |
| Thm 2.1(1) upper bound | **Yes**, up to a harmless constant slip | Incremental |
| Thm 2.1(2) lower bound | **Yes** | The log κ term at constant Γ appears new |
| Thm 2.1(3), d = 1 | Statement appears true; upper-bound proof has a gap (P1-5) | Appears new |
| Thm 2.2(1) | True; one step missing (P2) | Mostly in Anderson et al. |
| Thm 2.2(2), approx DP | **Not proved, not in the citations** (P0-3, P0-4) | – |
| Thm 2.2(3), phase transition | **False as stated** (P0-5) | – |
| Thm 2.3 | Repairable; block thresholds violated (P1-6) | Regression analogue of known mean-estimation results |
| Thm 2.4(1), pure GLM | Upper bound correct; lower bound narrower than stated | Appears new |
| Thm 2.4(2), self-concordant approx GLM | **Not proved** (P0-3) | – |

---

## P0: fatal to the paper as written

### P0-1. Part 1's main theorem is already published, and the paper does not say so

`arXiv:2407.20640` (Li–Wang–Ye, ICML 2024), Theorem 3.4, states (notation normalized):

> In the item-level setting, Θ̃(RepD(C)/(αε) + VC(C)/α²) samples are necessary and sufficient to (α,β)-agnostically learn C with ε-differential privacy.

That paper's Õ hides only polylog(1/α, 1/β). So "PRDim never couples with 1/α², not even logarithmically" was already known. `SOLUTION.md` describes the paper only as having "improved … bounds", which hides the overlap.

The bound is also **dominated by a corollary of the other Li–Wang–Ye paper it cites.** Theorem 3.6 of `arXiv:2510.01291` (COLT 2025) turns an (ε,δ)-DP realizable learner of size m into an agnostic one of size

O( m + (VC·log(1/α) + log(1/β))/(αε) + (VC + log(1/β))/α² ).

Take δ = 0 and the Beimel–Nissim–Stemmer realizable learner. This gives VC/α² with **no** log(1/α), whereas Thm 1.1 pays VC·log(1/α)/α². The idea of subsampling only the learner's input while scoring on fresh, unsubsampled data is also the stated idea of that paper.

*Possible residual contribution:* a short, self-contained, one-shot mechanism with an exact privacy proof. Claim that and nothing more.

### P0-2. Theorem 1.3 is Feldman–Xiao (COLT 2014), uncited

`arXiv:1402.6278`, "Sample Complexity Bounds on Differentially Private Learning via Communication Complexity", contains:
- the class `Line_p` over Z_p², under that name;
- LDim(Line_p) = 2 and PRDim = Θ(log p) (§5, Thm 5.3, with credit to Aaronson 2004 and Zhang 2011);
- a p-independent approximate-DP learner with O(log(1/δ)/α) samples at constant ε (Thm 1.3 and §6; in their notation β is the DP δ).

Its abstract states the unbounded pure-vs-approximate separation at LDim = 2. The word "Feldman" does not occur in `SOLUTION.md`, even though both Li–Wang–Ye papers are cited and the 2024 one cites Feldman–Xiao for this point. The second-moment incidence proof of PRDim ≥ ln(p/3) is correct and short, but it reproves a known fact.

### P0-3. The PTR mechanism of §2.4 has no utility on any dataset

The predicate P_stab (L343) requires every leverage score to be at most C₁d·ln(n/β)/n. Replace **one** row by a sufficiently long vector and its leverage tends to 1. Hence every dataset is within Hamming distance 1 of an unstable one:

d_stab(S) ≤ 1 for **every** S.

The test needs d_stab + Lap(2/ε) > 2ln(2/δ)/ε, so

Pr[release] ≤ ½·e^{ε/2}·δ/2 = O(δ).

Numerically, for Gaussian data with n = 20000 and d = 20, the maximum leverage goes from 0.0034 to 1.000000 after one change. At ε = 1 and δ = 10⁻⁶ the release probability is 4.1·10⁻⁷.

The closing remark about "mild outlier tail events" (L353) does not cover this. The failure is not a tail event; it happens on perfectly clean data. Avoiding exactly this obstacle is why Brown et al. need stable leverage filtering and why HPTR tests a different quantity.

**Consequences**
- The "self-contained PTR proof" advertised at L24 and L310 does not exist.
- Thm 2.4(2), second bullet (linear-in-d approximate DP for logistic regression), has **no** proof and no citation. It appears in the executive summary and the summary table as a result.

### P0-4. The approximate-DP regression rate is not in the cited papers

Thm 2.2(2) claims Θ̃( d/α² + d/(αε) + (d + log(1/δ))/ε ) and attributes the upper bound to two papers. Their actual statements are:

| Source | Sample complexity |
|---|---|
| Brown et al. `2404.15409`, Thm 5 | d/α² + d√log(1/δ)/(αε) + d·log²(1/δ)/**ε²** |
| Anderson et al. `2503.24321`, Thm E.5 | **d²**/α² + d/(αε) + (d + log(1/δ))/ε |
| HPTR, Liu–Kong–Oh `2111.06578`, Cor 4.16 (**uncited**) | d/α² + (d + log(1/δ))/(αε), up to log(1/α) |

None gives the claimed bound. The table in §2.6 and the remark that Anderson et al. are "sample-optimal" also omit their d²/α² term. They mean optimal subject to a statistical-query barrier.

The matching log(1/δ)/ε lower bound is asserted without proof. Anderson et al. (Remark 1.5) say they know of no lower bound for that term.

*Likely repairs.* For the lower bound, (ε,δ) group privacy against M → ∞ disjoint acceptance sets gives n ≳ log(ε/δ)/ε when κ or Γ is unbounded. For the upper bound, feed the paper's own score into the approximate-DP reduction of Hopkins et al. (restated as Thm 4.33 in Anderson et al.). Its volume condition must then be checked for **every** dataset that has a low-score point. The same route may rescue the GLM claim.

### P0-5. Theorem 2.2(3) is false in Γ

Claim: pure-DP risk is Ω(Γ²σ²) whenever n ≤ c·d·log((Γ+1)√κ)/ε.

**Counterexample, using the paper's own Thm 2.1(1).** Fix κ = 16, a small η > 0, and let Γ → ∞. Noise that is σ-sub-Gaussian is also σ′-sub-Gaussian for σ′ = Γ^{1−η}σ. Run the mechanism with noise level σ′, SNR bound Γ′ = Γ^η, and constant accuracy.
- It needs n = O_K( d + (d·log(Γ^η√κ) + log(1/β))/ε ).
- Its error is at most Γ^{1−η}σ with probability 1 − β.
- Its output always has Σ-norm O(√κ·Γσ), so log(1/β) = O(η·log Γ + log κ) makes the failure contribution negligible.

For η small relative to c and Γ large, this n lies inside the claimed trivial regime, yet the risk is O(Γ^{2−2η}σ²) = o(Γ²σ²).

**Where the proof breaks.** The packing uses balls of radius ασ with α ≤ 1/4. At radius Γσ/4, only log M ≍ d·log κ survives.

**Correct picture.** Risk is trivial until n ≍ d·log κ/ε. It then decays roughly as Γ²σ²·exp(−Θ(nε/d)), and reaches the fine regime at n ≍ d·log(Γ√κ)/ε. There is no sharp transition in Γ. Thm 2.1 itself is unaffected. The text at L24 needs the same correction.

---

## P1: real gaps, each with a repair

**P1-1. Thm 1.1, Part C drops a term (L151).** m₂ contains d·ln(eM/d)/(αε₂) with 1/(αε₂) = max(1/α², 1/(αε)). Part C bounds only the 1/α² branch. When ε < α, a term d·log(1/α)/(αε) remains and is never mentioned; `verify.py` test 2b omits it too. *Fix:* show VC ≤ O(PRDim + 1). On d shattered points with uniform D, one hypothesis is ¼-close to at most 2^{H(1/4)d} labelings. Averaging gives r ≥ (1 − H(1/4))·ln2·d − ln(4/3) ≈ 0.131d − 0.288. The remaining term is then absorbed by (r+1)·log(1/α)/(αε).

**P1-2. Thm 1.2, item 2 uses a non-instance (L165).** With D₀ = δ_(x₀,c₀) and D₁ = (1−4α)δ_(x₀,c₀) + 4αδ_(x₀,c₁), c₀ is optimal under **both** distributions because 4α < 1/2. A learner that always outputs c₀ succeeds on both. The realizable alternative needs a point where c₀ and c₁ agree, which may not exist. *Fix:* use labels Bern(½ ± 2α) at x₀. The excess error of the wrong label is 4α, the TV distance is 4α, and the coupling argument then works.

**P1-3. Thm 1.3, Step 1 is not (ε/2, δ/2)-DP (L190).** The paper's adjacency is *replacement*, which changes two counts. Independent Lap(2/ε) noise on each count gives loss ε, not ε/2 (worst log-ratio at ε = 1: 1.0000). The learner is then 3ε/2-DP. Read literally, with a single noisy threshold τ₁, it is worse: counts (10,9) versus (9,10) release only x with positive probability in one case and probability 0 in the other, and that probability is not O(δ). *Fix:* independent Lap(4/ε) per count and a threshold of about 4ln(4/δ)/ε + 1. Step 2 (matching gap) is correct.

**P1-4. PRDim(LINE_ℚ) = ∞ is not proved (L187).** F_p² does not embed in ℚ², and the "N×N grid" suggestion fails for the paper's D_L. On [N]×[2N²] with lines y = ax + b, **8 fixed horizontal strips** (8 is independent of N) are ¼-good for 82–84% of lines at N = 20, 40, 80. The averaging bound therefore gives no growth. Hashing modulo a random small prime also shows that bounded-integer LINE has PRDim only O(log log N), so no log N bound is available.

The claim is nevertheless true. *Proof you may use:*
- Let Q = lcm(1..k) with Q ≪ N. Put mass ½ on (x, ax+b) and ½ on (x, ax+b+Q), with x, a ∈ [N] and b ∈ [N²].
- A Fourier transform in y reduces the bilinear discrepancy to sup_ξ |1 − e(Qξ)|·‖(e(axξ))_{a,x≤N}‖/N.
- By Dirichlet, take |ξ − r/q| ≤ 1/(qN) with q ≤ N. If q ≤ k then q | Q and the first factor is O(Q/N). If q > k, the normalized norm is O(1/√k + √(log N/N)).
- Hence |H| ≥ Ω(√k), which is unbounded. A numerical check of the supremum at N = 150 gave 1.41, 1.01, 1.01, 0.85 for k = 1, 2, 3, 4.

*Simpler alternative:* replace ℚ by the algebraic closure of F_p. It contains LINE over F_{p^k} for every k, and the existing proof works over any finite field.

**P1-5. The d = 1 upper bound fails for the stated grid (L298).** No count of grid points per shell is given, and the needed count is false. Let |θ*|√Σ = s = Cα for a constant C > 16C₀. The geometric grid then has about (Γ/α)·log κ points between 0 and θ*/2, all in the shell at distance ≍ s, but only about Γ/s points in G. The ratio grows as Θ(log κ): 1557, 2295, 3770, 6721 at κ = 10⁴, 10⁸, 10¹⁶, 10³². The penalty there is only about αεn/log(1/α), so the argument yields **log log κ/(αε)**, not log log κ/ε. *Fix:* two stages. First localize θ* and Σ to constant accuracy at cost log log κ/ε, then use Lebesgue measure on the resulting interval.

**P1-6. Thm 2.3's block step violates its own sample threshold (L334).** Each block call needs n ≳ d_m/ε_m. With half the spectrum in block 0 and half in the last active block, this is Θ(d²/ε), while the theorem assumes only n ≳ d/ε. *Fix:* whenever n < C·d_m/ε_m, keep the Stage-1 estimate on that block. Its error is at most σ²a_max²2^{−2m}, which in that regime is at most the target (tr Σ^{−1/2})²σ²/(n²ε²) up to constants. Also, Stage 2 reuses the Stage-1 samples, so δ* depends on the data and the independence claim fails. Split the sample.

**P1-7. The novelty claims of Part 2 are overstated.**
- *"Linear in d, beating the d² log κ barrier":* Asi–Ullman–Zakynthinou (`arXiv:2302.01855`, **uncited**) already have pure-DP regression at d/α² + d·log(R+κ)/(αε), as tabulated by Anderson et al.
- *"log(Γ√κ) decoupled from 1/α":* Anderson et al. Thm 5.1 already has d·log(R√L)/ε. Setting L = 1 and R = Γ√κ gives exactly this term.
- *"Continuous concentric Σ-shell" and det(Σ) cancellation:* this is the volume-ratio condition max_{η′} log(V_{η′}/V_η)/(εη′) of Hopkins et al. (Thm 4.32 as restated in Anderson et al.), combined with the geometry-aware score of Anderson et al. and the resilience conditions of HPTR.
- *What seems new:* d/α² in place of d²/α² for pure DP with the decoupled log term; sub-Gaussian design; the log κ lower bound at constant Γ; the d = 1 dichotomy; and pure-DP GLMs.
- *Interpretation:* Thm 2.2(1) shows there is no κ cost once ‖θ*‖ ≤ R. The "κ dependence" is therefore log of the prior radius Γ√κ, not a cost of ill-conditioning. Say so.

---

## P2: smaller corrections

1. **Constant slip, L261.** The derivation gives (4/3)(1 + 2/√3)√2 ≈ 4.063, not 4. Use 5C₀ and adjust r₀. Nothing else changes.
2. **Parameter ranges.** The executive summary states the lower bound for all α, β ∈ (0, ½). Thm 1.2 assumes α < 1/8 and β < 1/4, and the uniform version fails as β → ½.
3. **Direct-sum remark (L196).** PRDim = Θ(d·log p) and the approximate-DP lower bound are asserted without proof, and the latter holds only as d·min(log p, log(1/δ))/(αε). "New Lower Bounds for Private PAC Learning" (`arXiv:2610.41980`) treats product classes and should be cited.
4. **Thm 2.2(1), inner shells.** G is truncated by the ball, so "exact cancellation" no longer applies. Use convexity: for convex K ∋ θ*, Vol((θ* + λ(G−θ*)) ∩ K) ≤ λ^d·Vol(G ∩ K).
5. **High probability to expectation.** Thms 2.2(3) and 2.3 bound expected risk, but Thm 2.1 is a fixed-β statement. The tail integration is missing.
6. **Thm 2.3, approximate-DP lower bound** is a one-line appeal to fingerprinting. Write it out for diagonal Σ.
7. **Thm 2.4 scope.** The lower bound is stated for every regular GLM, but the proof is headed "Logistic Regression". Assume φ = Θ(1) and α ≤ c explicitly. "Proof Sketch … (Full Details)" is a contradiction.
8. **`verify.py` claim (L421).** "Independently verified" overstates it; see below.

---

## Line-by-line results: what survived attack

**Thm 1.1 privacy: correct.**
- Case 1 (row in S₂): the weight changes by a factor in [e^{−ε₂/2}, e^{ε₂/2}] and the normalizer likewise, so the ratio is at most e^{ε₂} ≤ e^ε.
- Case 2 (row in S₁): every dichotomy on U₋ᵢ has 1 or 2 extensions, so e^{−1/2}μ ≤ μ_{U₁} ≤ 2e^{1/2}μ and Q₁/Q₀ ∈ [1/(2e), 2e]. Both neighbours share the same Q₀ and p.
- The bound (1 + p(2e−1))/(1 − p(1 − 1/(2e))) at p = ε/10 has log at most 0.526ε on (0,1].
- My search covered 250 random (class, hypothesis set, dataset) triples per ε, with **every** replacement neighbour enumerated. Worst |log-ratio|: 0.975 at ε = 1, 0.354 at ε = 0.4, 0.043 at ε = 0.05. No violation.

**Thm 1.1 utility: correct.** I rechecked the Jensen step, the Fubini step, the ⅜ε₂α exponent gap, the choice of m₂ and the five-way union bound.

**Thm 1.2, items 1 and 3: correct**, including Markov, group privacy and the 2M-hypothesis representation.

**Thm 1.3 combinatorics: correct.** VC = LDim = 2, the incidence identity, M(h) ≤ 9p/4, and the sensitivity-2, 1-sparse gap score all check.

**Thm 2.1(1): correct** up to P2-1. The score has sensitivity 1 and the base measure is data-independent, so the mechanism is pure ε-DP. Completeness holds for all θ ∈ G simultaneously. The two-way evaluation of Q, the shell ratio (128C₀2^j)^d with exact det(Σ) cancellation, and the outer bound using det Σ ≤ 1 are all right.

**Thm 2.1(2): correct.** Directions within 2/(3Γ√κ) of u_j and a packing at 2/(Γ√κ) give disjoint acceptance sets. The cap bound M ≥ (Γ√κ/2)^{d−1} holds, and group privacy over n rows finishes it.

**Lemma 2.4 and the Thm 2.4(1) upper bound: correct.** The terms dropped on corrupted indices are nonnegative, so the VC/anti-concentration argument is sound.

---

## `verify.py` audit

`python3 verify.py` exits 0 in about 0.4 s with all 8 tests passing. The suite is a sanity check on algebra, not a verification of the theorems.

| Mutation (run on an in-memory copy) | Test result |
|---|---|
| RN mechanism with p = 1, i.e. **no subsampling** | still PASS |
| Shell integral with the inner sample size cut 10× | still PASS (original sums underflow to 0.00e+00) |
| Fisher-shift test with one adversarial row | still PASS |
| "Resilience" test with large corrupted rows | **FAIL**, norm ratios up to 96.8 (the test uses only mild 4σ corruptions) |

Nothing tests the PTR step, the histogram in Thm 1.3, LINE_ℚ, the d = 1 shell counts, the Thm 2.3 block thresholds, or the d·log(1/α)/(αε) term. Every P0 and P1 error is in untested territory.

---

## Literature audit (through December 2026)

All 19 arXiv identifiers cited in `SOLUTION.md` resolve to the stated titles and authors. The three papers named in the review brief are real, and their attributions fare as follows.

| Paper | Finding |
|---|---|
| Li–Wang–Ye `2510.01291` | Real; COLT 2025 (PMLR 291). Described correctly, but it implies a bound stronger than Thm 1.1 (P0-1) |
| Brown et al. `2404.15409` | Real. Does not give the rate attributed to it (P0-4) |
| Anderson et al. `2503.24321` | Real. The d²/α² term is omitted (P0-4) |
| Li–Wang–Ye `2407.20640` | Real; ICML 2024 (PMLR 235). Contains the Part 1 headline; under-described (P0-1) |
| Brown–Hopkins–Smith `2301.12250` | **Wrong venue:** COLT 2023, not STOC 2023 |
| Aryanfard et al. `2611.08737` | Real; NeurIPS 2026; the min(n, d/ε) bound is as described |

**Must add**
- Feldman–Xiao `1402.6278`: contains Thm 1.3.
- Liu–Kong–Oh (HPTR) `2111.06578`: κ-free, linear-in-d approximate-DP regression.
- Asi–Ullman–Zakynthinou `2302.01855`: pure-DP regression linear in d.
- Dagan et al. `2411.00775`: known-covariance private mean estimation at tr(Σ^{1/2})/(αε), the direct analogue of Thm 2.3.
- Moran–Yan `2610.23160`: O(d log d) approximate-DP learning in Littlestone dimension; updates the "LDim-poly" entry in the table.
- Dharangutte–Sanyal `2610.41980`: lower bounds for product classes; also restates the Line_p separation and credits Feldman–Xiao.

**Should add:** Gaucher et al. `2611.06615` (spectrum adaptivity fails when Σ is unknown, which explains why Thm 2.3 needs known Σ) and d'Orsi et al. `2612.11336` (pure-DP covariance release).

My searches found no 2024–2026 paper that already contains the pure-DP GLM result (Thm 2.4(1)) or the d = 1 dichotomy. That is absence of evidence, not proof of novelty.

**Not checked:** the original wording of Open Problem #32. No statement of it turned up in the project folder, so I cannot judge whether the results answer the question as posed.

---

## Prioritized fix list

1. **P0-1, P0-2:** cite and credit Li–Wang–Ye (Thm 3.4; Thm 3.6) and Feldman–Xiao. Reposition Part 1 as exposition plus an alternative mechanism.
2. **P0-3:** delete the §2.4 mechanism. Withdraw the linear-in-d approximate-DP GLM claim until proved.
3. **P0-4:** restate Thm 2.2(2) with rates the citations support, or prove the decoupled rate.
4. **P0-5:** correct Thm 2.2(3) and L24. The trivial-risk threshold is d·log κ/ε.
5. **P1-1 to P1-6:** apply the repairs above.
6. **P1-7:** narrow the novelty claims and explain κ as prior radius.
7. **P2 items**, and change the verdict line from "Solved" to a statement of what is proved.
8. Add tests that fail on the mutations above.

**Path to acceptance:** a paper containing only Thm 2.1, Thm 2.4(1) and the repaired Thm 2.3, with honest comparisons to Asi–Ullman–Zakynthinou, Hopkins et al., HPTR and Anderson et al., would be worth refereeing again.
