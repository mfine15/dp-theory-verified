# Round-2 referee report: Open Problem #10 (turnstile count-distinct under continual observation)

## Verdict: MINOR REVISION

The repaired proofs are sound. Theorem 3 (two-phase and K-phase), the privacy and accuracy proof behind Theorem 4, Theorem 1C and the Parity-Fourier inequality in Theorem 5(2) all hold up. I found no error that breaks a mechanism or an exponent.

Four items must still be fixed. All are text-level, and none needs a new idea:

1. **Theorem 4(1)'s "if and only if" is not proved as stated.** The proof gives a polynomial version, not the little-o version.
2. **The pure-DP "tight at √(T/ε)" claim is missing the words "item-level".**
3. **The reference list has wrong titles for six of the seven arXiv papers**, and one paper is misdescribed.
4. **Theorem 3 says its mechanism is event-level DP without limiting this to private-phase events.** Read literally, that is false.

The event-level gap [T^{1/4}, T^{1/3}] remains open, and the submission says so.

## Status of the Round-1 required changes

| # | Round-1 issue | Status |
|---|---|---|
| 1 | Credit JKRSS'23 Alg. 1 and 3; add K^{1/3} corollary; define τ_J; prove τ_{j*} bound | **Resolved** |
| 2 | Cite HSS'24 Thm 7; drop the tautological "barrier" | **Resolved**, with a small misstatement of the definition (M1) |
| 3 | Replace the proof of Theorem 4 | **Resolved**; the newly worded "iff" overreaches (R1) |
| 4 | Theorem 3: Phase-2 outputs only, oblivious, constants for c ≠ 0, K-phase proof | **Resolved**; one wording gap (R4) |
| 5 | Restrict the parity bound to Tε = O(1); drop "ruled out" and "100% rigorous" | **Resolved** |
| 6 | Demote tree deconvolution to a remark; remove the Khintchine bound | **Resolved**; one wrong constant (M6) |
| 7 | Report Test 3 honestly; match LP claims to the script | **Resolved**; similar candour is needed for Tests 4B and 6B (M7) |
| 8 | Fix the Θ(T) example and the pure-DP table row | Example **resolved**. Table row **partly resolved** (R2) |

## Required fixes

### R1. Theorem 4(1): the equivalence is claimed at the wrong granularity

**The claim.** Error o(T^{1/3}) for arbitrary universes holds if and only if P(n,T) has error o(n) at n = T^{1/3}.

**The gap is in the "if" direction.** At n = T^{1/3} the light part uses w = 2T/n, so its error is √(T/n)·polylog = T^{1/3}·polylog. That is not o(T^{1/3}). The proof instead takes n = T^{1/3+ξ}, but the hypothesis says nothing about that n. An oracle with error n/log log n satisfies the hypothesis, and the construction then gives nothing below T^{1/3}.

The same slip appears in:
- the executive summary: "i.e., error o(n) at n = T^{1/3}"
- the comparison table: "Exact reduction"
- the roadmap in Section 7: "is equivalent to … o(n)"

**Fix: state it with polynomial savings.** Arbitrary-universe error O(T^{1/3−c}) for some c > 0 holds if and only if P(T^{1/3}, T) has error O(T^{1/3−c'}) for some c' > 0.

- *Only if:* trivial.
- *If:* pad the horizon to T' = T^{1+3ξ} with ξ = c'/2, so n = T'^{1/3} = T^{1/3+ξ}. The oracle error is T^{(1+3ξ)(1/3−c')} ≤ T^{1/3−c'/2}, and the light error is Õ(T^{1/3−c'/4}). Both are polynomially below T^{1/3}.

The quantitative n^γ T^η statement is correct as written and needs no change.

**Also state the privacy quantifiers.** The oracle is assumed at (ε, δ) but used at (ε/3, δ/4). Assume it for every constant ε ∈ (0,1] and every δ = 1/poly(T).

*My Round-1 report called "exact reduction" fair for P(n,T). That was too generous about the little-o form.*

### R2. "Pure ε-DP is tight at √(T/ε)" holds only at item level

JKRSS'23 Theorem 1.7 is an **item-level** lower bound. The literature bullet and the comparison table both omit this. In a paper about the event-level versus item-level gap, the omission changes the meaning, because the cited theorem says nothing about event-level pure DP. Write "item-level" in both places.

*Round 1 also cited this theorem without the qualifier.*

### R3. Reference titles and one description are wrong

I checked each arXiv abstract page. Only the JKRSS'23 title (2306.06723) is correct.

| arXiv | Title in SOLUTION.md | Actual title |
|---|---|---|
| 2408.11637 | Private continual counting of distinct elements in turnstile streams | **Private Counting of Distinct Elements in the Turnstile Model and Extensions** |
| 2409.17623 | Differentially private fully dynamic graph algorithms | **Fully Dynamic Graph Algorithms with Edge Differential Privacy** |
| 2505.23682 | Space-efficient continual count-distinct under differential privacy | **Differentially Private Space-Efficient Algorithms for Counting Distinct Elements in the Turnstile Model** |
| 2512.15981 | Continual observation under turnstile/dynamic updates | **Improved Lower Bounds for Privacy under Continual Release** |
| 2601.02257 | Matrix factorization improvements for continual turnstile count-distinct | **Improved Accuracy for Private Continual Cardinality Estimation in Fully Dynamic Streams via Matrix Factorization** |
| 2602.10360 | Continual observation turnstile count-distinct with multiplicative error | **Skirting Additive Error Barriers for Private Turnstile Streams** |

Further corrections:
- **Aryanfard et al. is a lower-bounds paper.** It proves event-level lower bounds for insertion-only matching, degree histogram and k-core, and item-level trade-offs. It does not "extend continual observation to … turnstile streams".
- The fifth author of 2505.23682 is **Tingting Ou** (T. Ou, not W. Ou).
- Cite **JKRSS'23 Theorem 1.6** for the event-level lower bound, with its form: Ω(min(√w/ε, T^{1/4}/ε^{3/4}, T)) for δ = o(ε/T). It is currently cited without a theorem number. It also shows that Theorem 3's T^{1/4}/ε matches in T but not in ε.

### R4. Theorem 3: say which events are protected

The mechanism reads the public phases in the clear: H, L, a_t(u) and m_pub(u) are all used without noise. It is therefore DP only for neighbours that differ in a **private-phase** event. The setup implies this, but "there exists an event-level (ε,δ)-DP mechanism" reads as full-stream privacy.

Add "with respect to private-phase events" to the theorem and the executive summary. The barrier then covers reductions that use privacy only for those events, which is what two-phase reductions do.

## Audit of the repaired proofs

### Theorem 3, two-phase: correct

- **High part.** 1[c₁ > k] changes at one k and 1[c₁ ≠ k] at two, so the sensitivities 1, √2, √2 and 2 are right. The identity D_t^H = Σ Y(u, −a_t(u)) is exact.
- **Low part.** There are at most √T public change points, and each node moves by at most 2. The joint bound √(1 + 4√T(L+1)) is right.
- **Online version.** Lazy sampling only reveals a restriction of one fixed infinite noisy array of sensitivity O(1). The remark is valid.
- **Obliviousness** is used exactly where the proof says, in the marginal-variance step.

### Theorem 3, K-phase: correct

- Collapsed prefix sums telescope to D_t^L at every public step.
- Support is at most w + K (add/remove) or 2(w + K) (replace), and the stacked array has sensitivity √K. With w = √(TK), both terms are (TK)^{1/4}.
- **My test:** 60,000 random two-item instances with signed multiplicities, both presence conventions, add/remove and replace (including same-item sign flips), K = 1 to 6. No violations. The support bound for add/remove and all array bounds were attained exactly, so they are tight.

### Theorem 4: the construction and its privacy proof are correct

- **Activation times.** The AboveThreshold noise scales are right. The zero-suppression coupling gives δ₁ = (e^{ε₁}+1)δ_act with no dependence on |U|.
- **Light part.** The support bound w + 3 holds for every s and is attained, so it is tight.
- **Unary handoff.** The boundary case t* = s_u is handled correctly, because the event at s_u is already in the block and ⊥ is appended in both streams.
- **Composition.** Placing the indicator of S_good(x) inside f(s) is the right way to handle a good set that depends on x. The total is (1/12 + 1/2 + 2/8)δ = 5δ/6.
- **Exponents.** (γ+η)/(2γ+1) and 1/4 + α/2 are right, and so is the condition γ/3 + η < 1/3. The β₁ condition is stricter than needed.
- **My test:** 1,327 streams (603 strict, 724 general) at T = 400, with randomised AboveThreshold halting. The decomposition was exact, the heavy streams differed in at most 1 position, and length was at most 3T in every case.

Two small slips remain; neither affects the result:
- **Rounding in S_good.** The walk can halt at m = ⌈7w/8⌉, which exceeds 7w/8 when 8 ∤ w. For example, w = 20 can halt at 18 > 17.5. The stated probability bound for S_good is then not quite right. Use ⌈7w/8⌉ in the definition; neighbours still satisfy m ≤ w for w ≥ 16. Test 7 uses only w = 16, where 7w/8 is an integer, so it cannot see this.
- **Length bound.** "n·w + T ≤ 3T" fails when w = ⌈2T/n⌉ rounds up (T = 1000, n = 30 gives 3010). The correct chain is |H_act|·w + T ≤ 3T, using |H_act| ≤ 2T/w.

### Theorem 5: correct, with the right scope

- **5(1)** Identity and variance are correct.
- **5(2)** The proof is complete: the flip structure, the density bound e^{Tε}, the 4 sinh² step and Parseval all check out.
- **Counterexample.** Verified in exact rational arithmetic: g(1) = 0, g(2) = 1 + b/a = 1.996, unbiased for all c tested from −20 to 39.
- **5(3)** Correct on the toy family, and now scoped honestly.

**The bound is weak where it is tested.** Using t = 1 alone gives min_t |E(−1)^{Z_t}| ≤ tanh(ε/2). At every (ε, T) in the LP grid this trivial bound is *smaller* than the proved one (ε = 1, T = 8: 0.462 versus 10.06). The new bound wins only when cosh(ε/2)·e^{Tε/2} < √T, roughly Tε < ln T. Say so.

**Free strengthening.** The minimum over [T] is at most the minimum over the first ⌈1/ε⌉ steps. For ε ≤ 1 and every T ≥ 1/ε this gives **O(ε^{3/2})**, with no Tε restriction. Caveat (a) should mention it. The fixed-ε, 1/√T question stays open.

### Theorem 1C: correct

The SVT composition, the uniform τ_j and the j* argument are complete. At w_max(t) = 0 the corollary's bound reads 0, so use max(1, w_max(t)).

## Minor points

- **M1.** HSS'24 defines "output-determined" through the **count sequence** only. SOLUTION.md adds "/ presence trajectories", which is a broader class. The extension is true: prepending (u*, +1) makes presence constant, so any two trajectories are 2ε-close. Present it as your own remark, not as their theorem.
- **M2.** "Σ|K_u| ≤ T" can fail by up to |H|, because offset 0 also counts. It is never used. Write T + |H|, or delete it.
- **M3.** State that the running-activity version also works for K phases, with support w + K + 1. At present only K = 1 is covered, so the K-phase proof needs m_pub in advance.
- **M4.** Corollary 1C.1's final "≤ Õ(T^{1/3}/ε^{2/3})" needs ε ≥ 1/T.
- **M5.** "Any lower bound beating T^{1/4} must…" should say "any reduction of this type".
- **M6.** In Remark 5.1 the inverse filter has ℓ1-norm ((1+q)/(1−q))² ≈ **4**/(1−q)², not 2/(1−q)². This agrees with the stated c₀ ≈ 4.

### M7. verify.py

It exits 0, and the printed numbers match Section 6. The structural tests (1, 2, 4A, 4C, 5, 7) are meaningful. Three results should be described more modestly:

- **Test 4B does not show T^{1/4} accuracy.** Its errors are far larger than the total number of items, so always outputting 0 would do better. Section 5 is candid about this for Algorithm C and should be here too.

  | T | Items in the universe | Reported max error |
  |---|---|---|
  | 1024 | 136 | 2092 |
  | 4096 | 528 | 5368 |
  | 16384 | 2080 | 7656 |

- **Test 6B's assertion against the exact bound is uninformative.** The trivial tanh(ε/2) is tighter at every grid point, and at ε = 3 the bound is 7043.8 for a quantity that is at most 1.
- **Test 7 never runs AboveThreshold.** Activation times are set by hand inside S_good, so it checks the handoff, not the release of s_u. The "bad-event" loop repeats one deterministic instance 100 times.

## Novelty and attribution

Attribution of 1A–1C and Theorem 2 is now honest, and the JKRSS'23 theorem, corollary and algorithm numbers cited all exist and say what is claimed. Theorems 3 and 4 remain the real contributions, and I still know of no prior version of either. I re-checked the cited papers this round but did not repeat the wider literature search.

## What is needed for acceptance

Fix R1 to R4. The S_good rounding, the length bound and M1 to M7 are strongly recommended. No further proof review is needed if R1 is restated with polynomial savings as above.

*Method: full read of all four files; verify.py run unmodified (exit 0); independent scripts for the K-phase, Theorem 4, rounding, length, counterexample and parity checks; arXiv pages checked for all seven recent citations. SOLUTION.md and verify.py were not modified.*
