# Referee Report: DP Open Problem #26 (Edge-DP Densest Subgraph, Matching, Sparsifiers)

**Date:** 2026-12-16. **Reviewed:** `SOLUTION.md` (sha256 `1e065918…`) and `verify.py` (sha256 `c8dc04eb…`). Neither was modified.

## 0. Verdict: MAJOR REVISION

As submitted, I would not accept this at STOC/FOCS/SODA. The core is salvageable.

**What survives**
- The main theorem is correct in the standard regime. For constant ε and δ ≤ n^-c, every (ε,δ)-edge-DP densest-subgraph algorithm has additive error Ω(log n/ε). I re-derived it line by line and found no prior paper that proves it.
- Theorem 3.2 (degree-sum release) is correct and appears to be new.

**What does not**
1. The "in particular" corollary of Theorem 1.1 is **false** over its stated parameter range. I give two counterexamples.
2. Proposition 1.2b claims the full planted-clique family cannot beat √(log(1/δ)/ε). This is **false**. That family gives Ω(log n/ε) in half a page, with a better α-dependence than Theorem 1.1 and no fingerprinting.
3. The mechanism in Theorem 2.3(2) **does not achieve** its stated bound. As written its additive error scales as γ^(-3/2), worse than the 1/γ it claims to improve. This is fixable.
4. Most of Part 2 is **already published**, in papers the solution itself cites. The overlap is not disclosed.
5. The Part 3 "exact tight bound" is false for large ε. The prior-art row omits the closest results, and the "residual √a gap" is partly an artifact of a lossy triangle inequality.

### Status of each result

| Result | Proof | Novelty |
|---|---|---|
| Lemmas 0.1–0.3 | Correct | Standard |
| Thm 1.1, main inequality β ≥ k/(6α) | Correct | New, but superseded by the elementary argument in P0-2 |
| Thm 1.1, "e.g." range and "in particular" corollary | **False** | – |
| Thm 1.2(1), pure-DP packing | Correct for large n; "every ε" conclusion false | Superseded by P0-2 |
| Prop 1.2b, PTR on a packing | Correct for the packing | Conclusion about the full family **false** |
| Thm 1.3, SPEM | Correct with 3n; stated constant (2n) not proved | Seems new; can be sharpened to log(nε)/ε |
| Thm 2.1, explicit kernels | Correct | Already in arXiv:2501.00926, Thm 18, up to constants |
| Thm 2.2(1), insertion-only lower bound | Correct | Same exponents and same gadget idea as arXiv:2512.15981, Lemma 3 |
| Thm 2.2(2), fully dynamic lower bound | Correct | Same expression as arXiv:2407.17619, Thm 8.1 |
| Thm 2.3(1), n^(1/3) and T^(1/3) upper bounds | Correct | arXiv:2512.15981, Lemma 6 and Cor. 1 |
| Thm 2.3(2), mixed error | **Proof and mechanism broken** (repairable) | Routine once repaired |
| Thm 2.3(3), fully dynamic upper bound | Correct | Exponents known (Raskhodnikova–Steiner) |
| Thm 3.1(a), mixed cuts | Correct | Ω(n) known on weighted graphs; the Δ=1 unweighted class is new |
| Thm 3.1(b), additive cuts | Correct | Weaker than the known Ω(√(mn/ε)) for ε < 1 and m ≳ n/ε |
| Thm 3.2, degree-sum graph | Correct | Appears new; bound improvable to √(aΔ) |
| Thm 3.3(1), star union | Correct up to a √2 constant | a=1, Δ=Θ(n) case is arXiv:2607.18846, Thm 3/61 |
| Thm 3.3(2), unknown center | Correct as log(ε/δ); stated as log(1/δ), which is false | Standard packing |
| "Sharpness conclusion" for all ε | **False** for large ε | – |

---

## 1. P0 findings (must fix)

### P0-1. The "in particular" corollary of Theorem 1.1 is false (`SOLUTION.md:98-100`)

**Claim.** For every constant α, every ε ∈ [C log n/n, 1] and every δ ≤ n^-c: β = Ω(log n/ε).

**Counterexample A (approximate DP).** Take δ = n^(-1/2) and ε = n^(-0.9), which are both in the stated range.
- Keep each edge independently with probability δ and publish the sampled graph. This is (0,δ)-DP, because neighbors can be coupled to differ with probability δ.
- By Bernstein and a union bound over sets, rescaled densities are accurate to O(√(ρ log n/δ) + log n/δ), uniformly over S.
- Since ρ ≤ n/2, outputting the densest set of the sample has error O(n^(3/4) √log n).
- The claim demands Ω(n^(0.9) log n). My computed upper bound is 8.6e-3 of log n/ε at n=10^12 and 1.1e-5 of it at n=10^30.

**Counterexample B (pure DP, δ=0).** Take ε = C log n/n. Theorem 1.3's own mechanism refutes the claim after one change.
- Let t₀ = max(1/ε, log₂(4/γ)). If the Stage-1 threshold τ is at most t₀, output V.
- Otherwise restrict Stage 2 to sets with |S| ≥ τ. The optimum qualifies, since |S*| ≥ 2ρ* + 1.
- Now C(n,s) ≤ (en/τ)^s, so Δ = (4/ε) ln(2en/τ) suffices. The total error is **O((log(nε) + log(1/γ))/ε)**.
- At ε = C log n/n with γ = 1/log n, the expected error is O(n log log n/log n) = o(n). The claim demands Ω(n/C).

**The "e.g." parameters are also false.** The text says N ≥ 2^(45α) and ε ≥ 100α ln N/N imply λ ≥ 40α. Computed values:

| α | N | ε | actual λ | needed |
|---|---|---|---|---|
| 1 | 2^45 | 100 ln N/N | 6.57 | 40 |
| 1 | 2^200 | 100 ln N/N | 8.37 | 40 |
| 2 | 2^90 | 200 ln N/N | 8.24 | 80 |
| 1 | 2^45 | **1** | 38.2 | 40 |

At N=2^60 one needs ε ≳ 5·10^12 · ln N/N.

**Fix.** State the corollary for ε ≥ n^(-1+c') and δ ≤ ε·n^(-c), with the constant depending on c and c'. Better, state the sharp pure-DP law Θ(log(nε)/ε) for constant α and nε above a constant. P0-2 gives the lower bound and Counterexample B gives the upper bound. Delete the "e.g." clause. The summary table repeats the error ("for all δ ≤ n^-c", "gap CLOSED").

### P0-2. Proposition 1.2b's conclusion is false, and planted cliques already give the main theorem (`SOLUTION.md:165-166`)

**Claim.** "Even the full C(n,k) clique family cannot beat √(log(1/δ)/ε) for (ε,δ)-DP", which "explains precisely why" the Beta family "was required".

The PTR mechanism is analyzed only on a *packing* F of well-separated cliques. Nothing is proved for cliques T ∉ F, and the claim fails there.

**Counter-theorem.** Let T be a uniform k-subset of V and G_T the clique on T. For any (ε,δ)-edge-DP mechanism M, write δ_k = δ(e^((k-1)ε) − 1)/(e^ε − 1). Then

> E[ρ_{G_T}(M(G_T))] ≤ (k(k−1)/2) · [ e^((k−1)ε)/(n−k+1) + δ_k/2 ].

*Proof.*
1. Let f_v(S) = 1[v∈S]/|S| if |S| ≥ 2, and 0 otherwise. Then 0 ≤ f_v ≤ 1/2 and Σ_v f_v ≤ 1.
2. With t = |S∩T|, ρ_{G_T}(S) = t(t−1)/(2|S|) ≤ ((k−1)/2) · Σ_{v∈T} f_v(S).
3. Pick v uniform in T and let T' = T∖{v}. The graphs G_T and G_{T'} differ in only **k−1** edges, not C(k,2). Group privacy gives E f_v(M(G_T)) ≤ e^((k−1)ε) E f_v(M(G_{T'})) + δ_k/2.
4. Given T', the vertex v is uniform over n−k+1 vertices and independent of M(G_{T'}). Hence E f_v(M(G_{T'})) ≤ 1/(n−k+1).
5. Sum over the k vertices of T. ∎

Since ρ*(G_T) = (k−1)/2, this yields

> β ≥ ((k−1)/2) · [ 1/α − k·e^((k−1)ε)/(n−k+1) − k·δ_k/2 ].

Choosing (k−1)ε ≈ min{ln(nε/(α log n)), ln(ε²/(αδ log(1/δ)))} gives β = Ω(min{…}/(αε)). For constant ε and δ ≤ n^-c this is Ω(log n/(αε)).

**Comparison**

| | Elementary argument | Thm 1.1 | Thm 1.2(1) |
|---|---|---|---|
| Privacy | (ε,δ) and pure | (ε,δ) and pure | pure only |
| α-dependence | 1/α | 1/α | 1/α² |
| α range | up to n^(c) | α ≤ λ/40, i.e. O(log n) | ε ≤ ln n/(32α²) |
| ε range | up to c·log n | ε ≤ 1 | ε ≤ ln n/(32α²) |
| n=10^6, ε=1, δ=10^-9, α=1 | β ≥ 4.1 | vacuous | n/a |
| n=10^12, ε=1, δ=10^-12, α=1 | β ≥ 10.1 | vacuous | n/a |
| n=10^30, ε=1, δ=10^-30, α=1 | β ≥ 29.7 | β ≥ 4.3 | n/a |

I checked the inequality exactly (full enumeration, n=11) on the solution's own Stage-2 mechanism in 27 settings, with no violation.

**Consequences**
- The stated reason earlier work was stuck is wrong. The loss came from moving the whole clique (C(k,2) edits) rather than one vertex (k−1 edits).
- The one-vertex idea is the direct analogue of the k-core lower bound in Henzinger–Sricharan–Zhu (arXiv:2402.18020, Thm 6), which isolates one vertex using d+1 edits. A referee will read the result as a short observation, not a new fingerprinting technique.

**Fix.** Retract the claim. Make the elementary proof the main theorem. Keep the Beta argument only if it gives something this one does not; I found no such regime except the weaker log(ε/δ) versus log(ε²/δ) dependence at small ε.

### P0-3. Theorem 2.3(2): the mechanism violates its stated bound (`SOLUTION.md:265-268, 283`)

The first threshold is τ₁ = B ≈ (2E+2)/γ, and the output is τ₀ = 0 until it fires. The proof uses τ_{j+1} − τ_j ≤ γτ_j + 1, which **fails at j=0**, where the gap is B and γτ₀ = 0.

A stream whose matching size rises to B−1 and then stops has error B−1 ≈ 2E/γ. The theorem promises γν + (1+γ)E + 1. Simulation of the mechanism as specified (ε=1, δ=10^-6, n=10^9):

| γ | E | B | error reached | claimed bound | violated |
|---|---|---|---|---|---|
| 0.2 | 7,224 | 72,249 | ≈72,248 | 23,119 | 5/5 |
| 0.1 | 9,984 | 199,699 | ≈199,698 | 30,953 | 5/5 |
| 0.05 | 13,827 | 553,139 | ≈553,138 | 42,177 | 5/5 |
| 0.02 | 21,144 | 2,114,524 | ≈2,114,523 | 63,859 | 5/5 |

The real additive error is Θ(E/γ) = √(log n log(1/δ))·log T/(ε·**γ^(3/2)**). That is worse in γ than the 1/γ of Fichtenberger–Henzinger–Ost. The pure-DP bullet degrades to 1/γ² in the same way.

**Fix (checked).** Use τ_{j+1} = τ_j + max(2E+2, γτ_j). The additive phase costs only O(1/γ) extra halts, so K = O(log n/γ) still holds and the claimed bound is restored with constant (3+γ)E+2. The repaired version had no violation at γ ∈ {0.2, 0.1, 0.05}.

Also drop "strictly improving". The comparison is (ε,δ)-DP against a *pure*-DP result, and the gain is just advanced composition.

### P0-4. Part 2 presents published results as new (`SOLUTION.md:10, 202-268`)

| Solution | Prior result |
|---|---|
| Thm 2.1: explicit degree-b output needs b = Ω(n/(αe^ε)) | **Dinitz–Li–Liu–Zhou, arXiv:2501.00926v5, §4.1 and Thm 18.** Same statement for (ε,δ)-DP with fractional weights and expected budgets: n/(2γ) − β ≤ e^(4ε)·n·b̄/(2(n−2)) + (n/2)δ₄. Only e^(4ε)→e^ε and the size-k family differ. |
| Thm 2.2(1): insertion-only Ω(min{n^(1/4), T^(1/4)}) | **Aryanfard et al., arXiv:2512.15981, Thm 1 and Lemma 3.** Same exponents, and the same augmenting-path gadget with O(d²) vertices and edges. Only the explicit ε^(-3/4) is added. |
| Thm 2.2(2): fully dynamic Ω(min{n, √(n/ε), T^(1/4)/ε^(3/4)}) | **Epasto–Liu–Mukherjee–Zhou, arXiv:2407.17619, Thm 8.1:** Ω(min(√(n/ε), T^(1/4)/ε^(3/4), n, T)), for ε-DP. **Raskhodnikova–Steiner, Cor. 5.8** gives min(T^(1/4), √N) for approximate DP. |
| Thm 2.3(1): n^(1/3) and T^(1/3) (approximate), √n and √T (pure) | **arXiv:2512.15981, Lemma 6 and Cor. 1.** Same uniform-threshold sparse-vector algorithm. |
| Thm 2.3(3): T^(1/3) fully dynamic | **Raskhodnikova–Steiner**, as tabulated in arXiv:2512.15981, Table 1. |

arXiv:2407.17619 is never cited. The other three papers are cited, but the solution does not say that they contain these results. It describes Aryanfard et al. as "first polynomial lower bounds" without giving the matching exponents, and it presents Theorem 2.1 as a separation *from* the paper that already proves it. For a document titled "Honest Verdict" this is the most damaging problem.

**Fix.** Attribute each row, and claim only the deltas: the ε-dependence, the e^ε constant, and the repaired 1/√γ bound.

---

## 2. P1 findings

### P1-1. The Part 3 "exact tight bound" is false for large ε (`SOLUTION.md:412`)
The conclusion Θ(√Δ + min{Δ, log n/ε}) carries no restriction on ε. Take ε = 4 ln n and use randomized response on every pair. The expected number of flipped pairs is at most n^(-2)/2, so the expected error is O(1/n), not Ω(√Δ). The lower bound actually proved is √Δ/(e^ε+1).

The upper bound also needs the trivial empty graph when Δ < log n/ε. That requires knowing Δ, so it is not "parameter-free". **Fix:** restrict to ε = O(1) and state the two-case mechanism.

### P1-2. The "residual √a gap" is misstated and partly self-inflicted (`SOLUTION.md:11, 377-388`)
The proof bounds ‖A_G‖ by summing over forests, giving 2a√Δ. Orient all forests at once instead: every row has at most **a** nonzeros and every column at most Δ. One Schur test gives **‖A_G‖ ≤ 2√(aΔ)**. The other terms are already O(√(aΔ)), since S/n ≤ 2a + Z_max and 2‖d‖₂/√n ≤ 2√(2aΔ). Therefore

> ‖L_G̃ − L_G‖ ≤ (8+2√2)·√(aΔ) + 6·Z_max.

I checked this numerically on K_{a,60−a} for a ∈ {1,2,4,6}.
- For a ≤ 1/(5ε) this matches Theorem 3.3(1), so the claimed open gap closes there.
- For ε = Θ(1) the solution's own lower bound is only √Δ, because min{a, 1/ε} = O(1). The gap as submitted is therefore a factor **a**, not √a. With the fix it becomes √a.

### P1-3. Part 3 omits the closest prior results
- **arXiv:2607.18846 (Fan et al.)** is cited, but not for these two results:
  - Spectral error Õ((nd)^(1/4)/√ε) at maximum degree d. This is the state of the art to beat, yet the table lists only min{Δ,√n}/ε. The new bound wins for small a and loses for large a. State the crossover.
  - Theorem 3/61, an Ω(√n) spectral lower bound from hidden stars with average degree O(1), valid for arbitrary matrix outputs. That is Theorem 3.3(1) at a=1, Δ=Θ(n).
- **arXiv:2611.19538 (Liu–Meng, "Tight Bounds for Differentially Private Cut Release", 14 Nov 2026)** is missing. It proves Θ(n log n/(εγ)) for mixed cut error on weighted graphs, superseding the "state of the art" row.
- **Ω(n) for mixed cuts** is already in arXiv:2611.06670, Thm 38, via weighted stars for constant γ. What is new in Theorem 3.1(a) is the unweighted degree-1 class and the Ω(dn) trade-off. Say so.
- **Additive cuts.** For unweighted graphs the known rate is Θ̃(√(mn/ε)) (Eliáš et al., SODA 2020, as restated in arXiv:2309.17330 §1). The table's √(mn)/ε is the *weighted* rate. Theorem 3.1(b) gives only √(mn) for ε ≤ 1, weaker by √(1/ε) once m ≳ n/ε, and this is not disclosed.

### P1-4. Other statements that are false as written
- **Theorem 1.2(1)**, "for every ε ∈ (0, ln n/(32α²)]": the conclusion Ω(log n/(α²ε)) exceeds the trivial n/2 for small ε (46,052 versus 50 at n=100, ε=10^-4). The cap k ≤ √n/(8α) must appear in the conclusion.
- **Theorem 3.3(2)** states log(1/δ). The proof gives log(ε/δ), and edge sampling refutes the stated form when ε ≪ δ. With the proof's choice K = ⌊1/(4δ)⌋ one gets only ε·min(n, 1/δ). Choosing K = min(n, ⌊ε/(4δ)⌋) gives the form claimed in the proof.
- **"Central … explicit matching TIGHT"** (table): no matching upper bound is stated or proved.
- **Intermediate δ** (n^(-o(1)) ≤ δ ≪ 1) is still open: lower bound log(1/δ)/ε, upper bound √(log n·log(1/δ))/ε. This belongs with the residual questions.

### P1-5. `verify.py` is much weaker than Section 7 claims
It exits 0 in 1.3 s. I ran mutation tests on a copy:

| Mutation | Result |
|---|---|
| SVT query noise × 10^6 | **still passes** |
| SVT never fires | **still passes** |
| SPEM score sign flipped, so it prefers the *worst* sets | **still passes** |
| SPEM slack Δ divided by 5 | **still passes** |
| Theorem 3.2 constant 6 → 2 | **still passes** |
| Theorem 2.1 denominator off by one | fails (correctly) |

- **SPEM utility is vacuous.** Δ = 21.4 while ρ* ≤ 2, so the bad set has size 0 in all four graphs.
- **The SVT check** asserts only `isfinite`. Its own printed error is 93 where the trivial bound is 100.
- **Never tested:** the geometric thresholds of Theorem 2.3(2), which are broken; the "e.g." range of Theorem 1.1, which is false; the Grothendieck step; Theorem 3.3(2); and Proposition 1.2b.

The sentence "All theorems … are independently verified computationally" must be removed or made true.

---

## 3. P2 findings

1. **Theorem 1.3 constant.** The statement has 4 ln(2n/γ), but the proof needs 4 ln(3n/γ) for total failure γ (`:172` vs `:181`).
2. **Theorem 3.3(1) leaves its class.** With |W| = 2Δ the maximum degree is 2Δ. Use |W| = Δ and state √(a'Δ).
3. **Neighbor relation.** Section 5.2 lets streams differ at one step, so an insertion can be *replaced*. The reduction does this, and then G_t and G'_t differ by a swap, contradicting "differ in at most one edge" (`:275`). Matching size still changes by at most 1, so only the wording and constants are affected.
4. **Theorem 2.2 Part 2** says "only 4 vertices" and lists five (`:253`).
5. **log(ε/δ) versus log(ε/(δ log(1/δ)))**: the table and Theorem 1.1 disagree.
6. **"Sparsifier".** Theorem 3.2 outputs a weighted *complete* graph. Call it a synthetic graph or spectral approximation.
7. **Theorem 3.1(a)** ignores the n − 2Ks leftover vertices. Their edges to blocks also cross with probability 1/2, so they belong in C_cross. The proof is unaffected.
8. **"Strictly worse than √n"** (`:293`) compares Ω(n) with √n/ε, and fails when ε < 1/√n.
9. **Graph classes.** "Trees" should be "forests". Deleting an edge leaves the class of trees, and the hard instances have isolated vertices.
10. **Tone.** Exclamation marks, "completely resolved" and "precisely" should go.

---

## 4. Line-by-line audit notes

- **Lemmas 0.1–0.3:** every step checked, including the case split in 0.1 and the boundary terms in 0.3 for λ < 1.
- **Theorem 1.1:** Steps 1–5 hold. The constants 0.33k, 6.08k/λ and 0.178k/α are right.
- **Theorem 1.2(1):** the size bound 2αk and the hypergeometric bound are right.
- **PTR:** sensitivity of g is at most 1, the pass probability is at most δ when the nearest clique changes, and g(G_T) ≥ (3/4)C(k,2). All right, for T ∈ F only.
- **Theorem 1.3:** sensitivity 1/2, budget split and tail sum are right.
- **Theorem 2.1:** the bijection (G,e) ↔ (G−e, e) and the count r = n−2k+2 are right.
- **Theorem 2.2:** formula (4), the factor 3, and the parameter balancing are right.
- **Theorem 2.3:** parts 1 and 3 are right, including the advanced-composition arithmetic for δ < 1/2.
- **Theorem 3.1:** the orientation averaging, the factor 4β/r, the 3β and 12β cut-norm steps, and the final constant are right.
- **Theorem 3.2:** all four terms and both sums (6Δ+6Z and 6(a+1)√Δ+6Z) are right.

---

## 5. Citation audit

Titles, authors and IDs were checked against arXiv for all 16 arXiv-numbered papers, and against Crossref where it returned a match.

| Citation | Result |
|---|---|
| 2105.13287, 2106.00508, 2211.10887, 2308.10316, 2312.07706, 2402.18020, 2510.11640, 2106.14756, 2409.17623, 2309.17330, 2406.02156, 2507.01873, 2611.06670 | Title and authors correct |
| 2501.00926 | Correct. "Differentially Private Matchings" is the earlier title. **Thm 18 undisclosed** |
| 2512.15981 | Correct. Also published in Proc. ACM Manag. Data (May 2026); add the venue. **Lemmas 3 and 6 undisclosed** |
| 2607.18846 | Title and authors correct. **"SODA 2027" unconfirmed:** arXiv lists no venue and search found none |
| 2406.02156 | Grouped under "SODA 2024", but posted June 2024, after that conference. Only 2309.17330 is the SODA 2024 paper |
| Hsu et al. (STOC 2014 / SICOMP 2016), Eliáš et al. (SODA 2020), Steinke–Ullman (FOCS 2017), Dinitz et al. (SODA 2025) | Confirmed on Crossref |
| Peng–Xu (COLT 2025) | Confirmed on arXiv (2507.14835); add the ID |
| Arora–Upadhyay (NeurIPS 2019), Upadhyay et al. (AISTATS 2021) | Papers surfaced in search; author lists and years not checked against proceedings records |

So "Every citation below was verified directly" (`:17`) is not accurate as written.

**Missing references**
- arXiv:2407.17619, *Sublinear Space Graph Algorithms in the Continual Release Model* (APPROX/RANDOM 2025).
- arXiv:2611.19538, *Tight Bounds for Differentially Private Cut Release*.
- arXiv:2508.02182, *Near-Optimal Differentially Private Graph Algorithms via the Multidimensional AboveThreshold Mechanism* (ESA 2025). It includes an Ω(log n/(εφ)) k-core lower bound and a pure-DP, α=1 densest-subgraph algorithm with error O((1+1/ε)√n), relevant to the stated open question.

**Was the main bound already known?** I found no 2024–2026 paper proving Ω(log n/ε) for densest subgraph. The papers I read that state the best lower bound give √(log n/ε). In plain-text extraction, 2407.17619 and 2508.02182 can look as if they claim Ω(log n/ε), but both have a square root. This is a search result, not proof of absence.

---

## 6. Prioritized fix list

**P0**
1. Restrict the Theorem 1.1 corollary and summary row to ε ≥ n^(-1+c'), δ ≤ ε·n^-c. Delete the "e.g." clause.
2. Retract Proposition 1.2b's claim about the full clique family. Replace the main proof with the one-vertex argument.
3. Repair the thresholds in Theorem 2.3(2) and drop "strictly improving".
4. Attribute Theorems 2.1, 2.2, 2.3(1) and 2.3(3) to prior work and claim only the deltas.

**P1**
1. Restrict Part 3 tightness to ε = O(1) and handle Δ < log n/ε.
2. Replace a√Δ by √(aΔ) and restate the residual gap.
3. Add the missing prior results for cuts and spectra, and correct the √(mn/ε) rate.
4. Correct Theorem 1.2(1), Theorem 3.3(2), the "TIGHT" label, and the intermediate-δ gap.
5. Make `verify.py` fail under the mutations above, and test the repaired Theorem 2.3(2).

**P2:** items 1–10 of Section 3, plus the citation corrections.

**After revision,** the publishable core is the tight densest-subgraph bound (short proof, sharp log(nε)/ε law) and the √(aΔ) + log n/ε spectral bound. That is a good short paper, not a resolution of all three subproblems.

---

*Reproduction.* Scripts are in `/tmp/ref26/chk/`: `adv.py` (P0-1, P0-2), `adv2.py` (P0-3, P1-1, P1-2, P1-4), `fix.py` (repaired thresholds), `mut.py` (mutation tests; takes the path to `verify.py`). Papers read are in `/tmp/ref26/papers/`. `/tmp` may be cleared on reboot.
