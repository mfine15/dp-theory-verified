# Round-2 referee report: Open Problem #9 (streaming DP space bounds and pan-privacy)

**Verdict: MINOR REVISION**

Every blocking flaw from Round 1 is fixed. I re-derived Theorems 1, 2, 3, 4, 5A and 5B line by line and found no error in their main statements or proofs. `verify.py` passes all five suites (exit 0, about 11 s CPU).

Four items must be fixed before acceptance. All are local edits:

1. **The Epasto–Lyu–Manurangsi citation has a wrong title**, and the comparison omits their quantile lower bound, which already holds on a binary domain (§2.1).
2. **Proposition 4.2 is false as quantified**, because it puts no upper limit on ε. Adding Theorem 4's hypotheses repairs it (§2.2).
3. **The §5.3 "open problem" has a short positive answer**, so it should not be presented as open (§2.3).
4. **Theorem 4 never states the stream length it needs** (§2.4).

---

## 1. Status of the Round-1 findings

| Round-1 finding | Status | Check made this round |
|---|---|---|
| Theorem 5C false | **Resolved** | The theorem, the path-independence lemma and the "refutes the conjecture" claim are gone. All three counterexamples are regression tests. §5.3 has a new problem (§2.3). |
| Theorem 4 Part 5 not a separation | **Resolved** | Now Proposition 4.2, labelled as an output-DP bound. It compares equal-length streams i^{2m} and j^m i^m. The wrong Count-Min upper bound is withdrawn. New issue in §2.2. |
| Theorem 4 Parts 1–4, intrusion time | **Resolved** | Twin blocks are correct (§3). |
| Theorem 2, Binary Median unproved | **Resolved** | The proof is correct (§3). |
| Theorem 2, hash near-uniformity; "strictly dominating" | **Resolved** | P > max(N, 6T²) gives μ < C/3 + 1/(6T) ≤ C/2. The comparison is limited to Δ ≪ εT. |
| Theorem 1, constant 0.07 | **Resolved** | Now 0.081. The exact value is 0.0806. |
| Theorem 1, Median parameters | **Resolved** | k₁ = ⌊2Δ⌋+1 and n₀ = gW are correct, including W = 0. |
| Theorem 1, Ω(1/ε) inside the "max" | **Resolved** | Stated separately. |
| Theorem 1, scope (F₀, 0<p<1, additive only) | **Resolved** | Disclosed in the summary, the remark, the §6 table and §7. |
| Venues (STACS 2009, APPROX-RANDOM 2009) | **Resolved** | Both confirmed. |
| Theorem 3, sampling, universe, scope | **Resolved** | Rate 500/g, Chebyshev, hashing to 250T², polylog floor. One loose aside (§4). |
| Theorem 5A, failure probability | **Resolved** | 2β⌈log₂(n+1)⌉ per query, with a correct non-adaptive argument. |
| Theorem 5B, pure-DP misstatement | **Resolved** | O(log d/ε) for pure DP, O(log(1/δ)/ε) for approximate DP. |
| §6 table, p>2 | **Resolved** | The false R-pass entry is gone and Woodruff–Zhou is cited. |
| Balcer et al. and Mir et al. uncredited | **Resolved** | Credited accurately. One further disclosure needed (§4). |
| Comparison with Epasto et al. | **Partly resolved** | "Incomparable" is right, but see §2.1. |
| "Complete", "sharp", "tight" | **Mostly resolved** | "Matching-regime" survives in two places (§4). |
| `verify.py` weaknesses | **Mostly resolved** | One advertised check does not exist (§5). |

---

## 2. Required changes

### 2.1 Epasto–Lyu–Manurangsi: wrong title, missing overlap

**Title.** The References list *"Unconditional Space Lower Bounds for User-Level Differentially Private Continual Release"*. No version I found has that title:
- arXiv 2602.12209: *Keeping a Secret Requires a Good Memory: Space Lower-Bounds for Private Algorithms*
- ICML 2026, PMLR 306:28058–28070: *Keeping a Secret Requires a Good Memory: Unconditional Streaming Lower-Bounds for Differentially Private Algorithms*

**Overlap.** Their Theorem 2.3 extends the same space bound to MaxSelect (d ≥ 2) and to **Quantile for every U ≥ 2**. So an unconditional user-level space lower bound for quantiles on a binary domain is already published.

- My Round-1 report missed this too.
- The submission lists Binary Median as a main result and never mentions Theorem 2.3.
- The results remain incomparable: theirs is continual-release with changing user values and (1±0.1) slack; Theorem 1 is one-shot, multi-pass and additive.
- The overlap must be stated in the Executive Summary, the Before/After table and the Theorem 1 remark.

The other titles I checked are fine: Balcer, Woodruff–Zhou, Gronemeier, Jayram, Lebeda–Tětek, Amin–Joseph–Mao, Cheu–Ullman and Dinur et al. For Mir et al. the PODS title is correct, but arXiv 1009.1544 is titled *Pan-private Algorithms: When Memory Does Not Help*.

### 2.2 Proposition 4.2 needs a range for ε and δ

The proposition allows any ε. For large ε it is false.

**Counterexample.** Take d = 2, p = 2, ε = 10, β = 0.2, δ = 10⁻⁹.
- Add geometric noise at level ε/2 = 5 to each of the two counts. One substitution changes each count by at most 1, so this is (10, 0)-DP.
- Both noises are zero with probability ((1−e⁻⁵)/(1+e⁻⁵))² ≈ 0.973, so the norm is exact: Δ = 0 with failure probability below 0.2.
- The proposition claims Δ = Ω(0.586·log(5)/10) > 0.

The proof loses this case in rounding, since m = ⌈(2Δ+1)/(2−2^{1/p})⌉ ≥ 2 even when Δ = 0.

**Fix.** Assume ε ≤ (ln 2)/2 and δ ≤ ε/20, as in Theorem 4.
- Then β + δ/ε ≤ 0.3, so e^{mε} ≥ 2.5 and m ≥ 3.
- This gives Δ ≥ ((2−2^{1/p})(m−1) − 1)/2 = Ω(m).
- The displayed step then gives mε ≥ L − ln(8/3) ≥ 0.29·L, where L = min{log(1/β), log(ε/δ)} ≥ log 4.

The δ condition is also needed for the displayed chain. At β near 1/4 and δ = ε/2 it yields only e^{mε} ≥ 1.

### 2.3 The §5.3 "open problem" is answered by a short construction

§5.3 asks for 1-intrusion (ε,δ)-pan-private 0.8-Majority with T = poly(log(1/δ))/ε, independent of d, in polylog(d, T, 1/δ) bits. The two-phase idea that I sketched in Round 1, and that §5.3 repeats as "future work", does work. I now have a proof.

**Algorithm** (known length n, substitution adjacency, ε ≤ 1, δ₀ = δ/10).
- Draw a pairwise-independent h: [d] → {0,1}^ℓ with 2^ℓ ≥ (n+1)²/δ₀.
- **Phase 1 (first n/2 items).** For each bit j keep A_j = Lap(ℓ/ε) + #{s : h(x_s)_j = 1}. At the end, add fresh Lap(ℓ/ε) to each A_j, threshold at n/4 to obtain a signature b, and erase A.
- **Phase 2.** Keep C = Lap(1/ε) + #{s : h(x_s) = b}. When a matching item arrives, C ≥ τ and the slot R is empty, set R ← x_s. Use τ = ln(1/δ₀)/ε.
- **Output.** Return R if it is non-empty and C + Lap(1/ε) ≥ 2τ, with fresh noise. Otherwise return ⊥.

**Privacy.** Let G be the event that all items of σ ∪ σ′ have distinct signatures. Then Pr[¬G] ≤ δ₀, and h is independent of the data. Fix h ∈ G.

*The differing item is in Phase 1.*
- If the intrusion is at or after the differing position, everything the adversary sees is post-processing of the Laplace-noised vector A, followed by a common suffix.
- If it is before, the states are identically distributed and the fresh noise at the end of Phase 1 protects b.
- Phase 2 is the same in both streams given b. This case is (ε, 0).

*The differing item is in Phase 2.*
- The signature b has the same distribution under both streams. Given b, at most one item u has h(u) = b, so the match count N_t differs by at most 1.
- C changes only when a match arrives. So R ≠ ⊥ exactly when N_t ≥ 1 and C_t ≥ τ. This is the path-independence that the withdrawn algorithm lacked.
- Replace R by the idealized flag 1[C_t ≥ τ], and the output by 1[C_n + fresh noise ≥ 2τ]. The real run differs only if C_n exceeds τ by noise alone, or if fresh noise exceeds τ. Each has probability at most δ₀.
- The idealized pair (C_t, output) is (ε, 0)-DP. After the differing position it is post-processing of C_t. Before it, the fresh output noise covers the change.

The total is at most (3 + 2e^ε)δ₀ ≤ δ.

**Utility.** In the first half each signature bit of the majority item has count at least 0.3n or at most 0.2n, and the second half has at least 0.3n matches. So n = O(ℓ·log(ℓ/β)/ε) suffices, plus O(log(1/(δβ))/ε) for Phase 2. With ℓ = O(log(n/δ)), δ ≤ ε and constant β this is polylog(1/δ)/ε.

**Space.** O(log d) bits for the seed and the stored item, plus ℓ counters of O(log(n/(εδ))) bits, with discretized and truncated noise.

**Numerical checks.**
- The exact hockey-stick divergence of the real Phase-2 pair (state, output), over a grid of match counts, was at most 4.7e-5 at δ = 10⁻³ and at most 4.9e-8 at δ = 10⁻⁶, for ε between 0.1 and 1. It stayed well below δ in every case.
- With d = 2¹⁰⁰, n = 30,000, ε = 0.5 and δ = 10⁻⁶ it returned the majority item in 75 of 75 runs, across three stream orders.

**Required change.** Either include this as a theorem after checking it independently, or stop calling the question open. Affected places: Summary item 5, the Before/After table, the §5.3 title, the §6 Majority row and Bottleneck C. The three documented attacks remain valid as an explanation of why the *naive* algorithm fails. I found no published statement of this result, but my search was brief.

### 2.4 Theorem 4 must state the stream length

The definitions bound stream length by T, but Theorem 4 never says how large T must be. The proof uses streams of length up to 2bmd′ ≤ dm. Add the hypothesis T ≥ d·max(1, ⌊(ln 2)/(2ε)⌋), or T ≥ 2bmd′ for the chosen (b, m). For comparison, Balcer et al. state n ≥ k/ε explicitly.

---

## 3. Verification of the new proofs

**Twin-block padding (Theorem 4, Parts 1–4): correct.**
- Every prefix has length bmd′. Flipping x̃_j changes exactly positions (j−1)bm+1 to jbm, so group privacy over bm substitutions applies at the fixed step t₀.
- The per-pair contributions are bm^p, 2bm^p, bm^p and 2^p·bm^p. They sum to the stated identity, including at p = 0.
- The prefix term bm^p·d′ cancels in the difference. The coefficient 2^{p−1} of ⟨1, y⟩ is right.
- δ′ < 0.025 and d′ ≥ 2 both hold.
- I checked the identity and the flip positions for all x̃, ỹ with d′ = 3, three (b, m) pairs and seven values of p. There were no mismatches.
- Decoder: for d′ = 8 and 10, I tested every candidate vector against a worst-case 4% corruption with noise biased toward it. The bound d_H ≤ 16η² was never violated, and at η = √d′/16 only the true vector survived.
- The ℓ_p conversion in Part 4 is correct. It silently assumes Δ ≤ 2m·d^{1/p}; the other case is immediate and deserves half a sentence.

**Binary Median (Theorem 2): correct.**
- A user who emits both 0s and 1s affects both arrays. Each array is (ε/2, 0)-DP on all streams, so basic composition gives exact (ε, 0)-DP.
- Both utility branches give rank error at most Δ, and the substituted threshold 64·ln(4/β)·ln(32T/β)/ε is right.
- The Bellare–Rompel chain held at all 200,000 random (T, β, Δ) settings I tried.

**Theorem 1: correct.** 300,000 random (T, ε, Δ) settings, for both Sum and Median, gave no violation of any parameter inequality. The rank inequalities force output 1 on NO instances and output 0 on the base stream.

**Theorem 3: correct.** The five failure events sum to 0.01. The per-row bounds 0.24 and 0.04 are right, and the space bound follows.

**Theorem 5A: correct.** A query outside the ambiguous zone forces its whole ancestor path, so the reachable set is fixed in advance. The loop invariants give error at most Δ + ½.

**Theorem 5B: correct.** The edge cases, the approximate-DP case split and the exponential-mechanism sensitivity all check out.

---

## 4. Small corrections

1. **"Matching-regime"** in the opening paragraph and the §3 title. Theorems 1 and 2 differ by a factor of about Δ, as §7 admits. Remove the phrase.
2. **Theorem 4 Part 3** hides a p-dependent constant: m^p is only (c/ε)^p. Write Ω_p, or state the bound with m^p as the §6 table does.
3. **Theorem 4 Part 1 against Balcer et al.** The submission advertises the milder δ condition but not its stricter failure probability: β ≤ 10⁻³, against their β < 0.1. The 85-copy amplification only applies for ε ≤ 0.004. State both differences.
4. **Theorem 3, dyadic extension.** The "O(log T) space overhead" is asserted, not proved. Choosing the scale that maximizes g_ℓ·ℓ² and applying Cauchy–Schwarz gives a factor O(log² T) in my sketch. Say "polylog(T) overhead" and include the argument, or label it a remark.
5. **"Best known" F₀ upper bound.** Digalakis–Karystinos–Garofalakis (arXiv 2111.08784) improve the Dwork et al. density estimator. I did not determine whether the asymptotics change. Check it, or say "published" instead of "best known".

---

## 5. `verify.py`

The suite now covers the Round-1 gaps: exact Theorem 2 parameters, real F₀ and F_p computations, twin-block prefixes, Lemma 4.1 at 400d′ rows, and the withdrawn algorithm's failures. Remaining issues:

- **An advertised check does not exist.** Line 26 of the docstring lists "Lower-bound optimization crossover at p = 1/2". The check was removed, as the revision notes say. Delete the line.
- **"4% adversarial row corruption"** (Test 4c, also SOLUTION §8) is random ±10⁶ noise on random rows, which is the easy case. Relabel it, or test targeted corruption. My targeted version passes.
- **Test 4c prints "VIOLATES DP!" at η = 0.20√d′ and 0.60√d′**, beyond the theorem's threshold of √d′/16. Note that these rows are empirical only.

---

## 6. Assessment

With §2 fixed, I would accept the results as correct and fairly positioned. The new content is Theorem 1 (one-shot, multi-pass, additive), Theorem 2, and the F_p and ℓ_p extensions in Theorem 4. The quantile overlap in §2.1 narrows the novelty of the Median case a little. A proved version of §2.3 would add a positive result to the pan-privacy part.

My venue view is unchanged: PODS or a similar venue fits better than STOC/FOCS.

## Sources

- [Epasto–Lyu–Manurangsi, arXiv 2602.12209](https://arxiv.org/abs/2602.12209) and the [PMLR page](https://proceedings.mlr.press/v306/epasto26a.html). I read the introduction, setting, main theorems and Theorem 2.3.
- [Balcer–Cheu–Joseph–Mao, arXiv 2004.09481](https://arxiv.org/abs/2004.09481). I re-read Lemmas 3.8–3.9 and Theorem 3.10.
- [Mir et al., arXiv 1009.1544](https://arxiv.org/abs/1009.1544). Title and authors only this round.
- [Digalakis–Karystinos–Garofalakis, arXiv 2111.08784](https://arxiv.org/abs/2111.08784). Abstract and introduction only.
- Titles or venues only: [Woodruff–Zhou](https://arxiv.org/abs/2105.03773), [Gronemeier](https://arxiv.org/abs/0902.1609), [Lebeda–Tětek](https://arxiv.org/abs/2301.02457), [Amin–Joseph–Mao](https://arxiv.org/abs/1911.01452), [Cheu–Ullman](https://arxiv.org/abs/2009.08000), [Dinur et al.](https://arxiv.org/abs/2302.05707). Jayram was confirmed from search results.

`SOLUTION.md` and `verify.py` were not modified.
