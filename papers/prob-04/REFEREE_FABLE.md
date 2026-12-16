# Referee report: Open Problem #4, `SOLUTION.md`

**Verdict: MAJOR REVISION**

- The core theorems (1a, 1b, 2) are correct as proved. Theorem 1a survived every attack and appears to be new.
- Lemma 1's second sentence is **false**. It is fixable, and Corollary 1 then holds with a worse constant.
- The "χ(G_α)" claim and the "rules out *all* black-box decoder reductions" claim are **false** as written. Counterexamples are below, with total VC ≤ 2.
- The "remaining frontier" in §1 and §5 is **wrong**. Stemmer–Tsfadia, which the document cites, already proves Ω(L log L) at VC 2. This closes two of the questions the document lists as open.
- Theorem 2 is essentially Moran–Yan's Theorem 2 (the "structural exponential mechanism"), and this is not disclosed.

Nothing here resolves Open Problem #4. The document's own label ("barrier / conditional") is fair on that point.

## 1. Soundness table

| Item | Status | Comment |
|---|---|---|
| Lemma 1, identity inf(err₁+err₂)=Δ | **Holds** | |
| Lemma 1, "α-conflict ⇒ Δ > 2α" | **False** | The proof shows the converse. Correct statement: conflict ⇒ Δ > α (sharp). |
| Theorem 1a (distributional packing) | **Holds** | Every step checked. No dependence on \|X\|, \|C\| or d_L. Cosmetic issue at γ→1. |
| Theorem 1b (2^{Ω(v/γ)} lower bound) | **Holds** | |
| Corollary 1 (formal statement) | **Holds after fix** | Invoke Theorem 1a with γ=α, not 2α. Only the constant changes. |
| Corollary 1, "Significance" item 1 | **False as stated** | Missing 1/(αε) factor. Misses list-decoding / measure packings. |
| Corollary 1, "Significance" item 2 (χ) | **False proof step** | Pairwise compatibility does not give a common hypothesis. |
| Theorem 2, privacy | **Holds** | Unconditional, under substitution, for all ε>0 and δ<1. |
| Theorem 2, utility | **Holds** | Replace Δ by max(Δ,1) and log(A/αε) by log(2+A/αε). |
| Theorem 3.1 (flats), privacy | **Holds** | Including non-realizable S. |
| Theorem 3.1, sample bound | **Minor gap** | Needs ε ≤ 1. The subspace corollary needs a rank cap (§4.2). |
| Theorem 3.2 (k-unions), privacy | **Holds** | |
| Theorem 3.2, sample bound | **Gap, fixable** | The VC step loses a log k · log(1/α) product (§4.3). |
| §1 / §5 frontier | **False / outdated** | See §5.1. |

## 2. Theorem 1a: detailed audit

**Does it avoid |X| and d_L? Yes.** The distributions are never merged into one reference measure. `μ = ΣD_i` is used only to define densities, and no bound is taken under it. A net under μ/M would have cost a factor of M or log M. Instead, each round takes a net under a *single pivot's* residual measure, where Haussler's bound is domain-free.

Steps checked:

1. **Peeling inequality (1).** Correct in both cases.
2. **Net.** Separation η/2 = γ/(16T) gives exactly K = e(v+1)(32eT/γ)^v. Clusters have D̄_t-diameter ≤ η, hence D_{i_t}-mass ≤ w_t·η ≤ η.
3. **Mass drop (I1).** {c_j≠c_{i_t}} ⊆ E_j ∪ B_j, and the B_j part costs at most D_{i_t}(B_j) ≤ η. Correct. It uses the *residual* overlap from (I2), as it should.
4. **Overlap preservation (I2).** This is the delicate step. On E_j ∩ {c_j≠c_k} we have c_j=c_{j₀}, so x ∈ B_k. The peeled mass there is at most D_{i_t}(B_k) ≤ η. Correct, and it is the real idea of the proof: after clustering, the peeled mass is useless for separating cluster members.
5. **Termination.** γ_t − η ≥ 5γ/8 for t ≤ T−1, so W_T ≤ −1/4. Correct.
6. **Unrolling.** Correct for K ≥ 2.

**Attempted counterexamples (all fail).**
- *"Pairwise overlap forces a common region":* it does not. In the dyadic threshold construction the D_i share only the root, and most pairs overlap at a pair-specific node. The theorem survives because an overlap budget of 1 permits only about 1/γ such levels.
- *v=1 thresholds:* the document's LP gives γ\* = 1/log₂M for M = 2, 4, 8, 16, so M = 2^{1/γ}, inside the bound.
- *v=2 (lines, PG(2,q), intervals, random subsets of lines):* none approaches the bound.
- I ran the one-step peeling map on 4,000 random instances (36,486 surviving pairs) with η set to the true cluster diameter. Both invariants held, with worst slack −1.5e−16 (rounding).

**Cosmetic.** exp(O((v/γ)log(1/γ))) equals 1 at γ=1, yet M=2 is possible there. Write log(2/γ) or log(e/γ).

**Theorem 1b.** Code size, d_min/(vk) ≥ γ, the GV bound and the midpoint/ancestor argument are all correct.

## 3. Errors in Lemma 1 and Corollary 1

### 3.1 Lemma 1, second sentence is false
Take α = 1/5, X={a,b}, D₁=D₂ with D(a)=3/10, and c₁, c₂ differing only at a. Every h errs at a on one task, costing 3/10 > α, so the tasks conflict. But Δ = 3/10 ≤ 2α = 2/5.

The proof shows "Δ > 2α ⇒ conflict", which is the converse. The right direction: the pointwise minimiser has error sum Δ, so each error is ≤ Δ, and hence **conflict ⇒ Δ > α**. The true relations are

  Δ > 2α ⇒ conflict ⇒ Δ > α.

Corollary 1 survives by applying Theorem 1a with γ=α. "G_{γ/2}" should also not be used as the name of the graph {Δ ≥ γ}, because the two graphs differ.

### 3.2 "An M-colouring of G_α yields an M-hypothesis α-cover" is false
A colour class is only *pairwise* compatible. There is no Helly property.

- **Small example.** X=[3], D uniform, α=1/3, concepts 000, 110, 101, 011. Every pair has a common α-good h, but all four do not.
- **Unbounded gap, total VC ≤ 2.** Let X=F_q². For each of the q²+q lines ℓ, let c_ℓ be a uniformly random subset of ℓ (0 elsewhere), and D_ℓ uniform on ℓ.
  - VC ≤ 2: three shattered points would lie on one line ℓ, and then only c_ℓ can contain two of them.
  - Two lines meet in at most one point, so Δ ≤ 1/q. For any α ≥ 1/q there are **no edges**, so **χ = 1**.
  - For fixed h, Pr[err_ℓ(h) ≤ 1/4] ≤ e^{−q/8}, independently over ℓ. A union bound over 2^{q²} hypotheses shows no h serves more than O(q) lines. So any 1/4-cover of the family needs **Ω(q)** hypotheses.

So "a strong lower bound must have χ(G_α) ≥ 2^{Ω(n)}" is unproven (§2, Corollary 1 item 2, §5.2). What is true, and standard (BNS'13), is that the **cover number / representation dimension** must be ≥ exp(Ω(αεn)). The correct obstruction is a hypergraph or fractional quantity, not χ.

### 3.3 The "all black-box decoder reductions" claim is false
The formal corollary covers only decoders that pin p down to within *half the packing distance*. It does not cover list decoding or measure (fractional) packings, which are also black-box in h.

- **Documented counterexample at VC 2: lines over F_p².** Let D_ℓ = ½Unif(ℓ)+½Unif(F_p²) and α = 1/10.
  - An α-good h for ℓ has density ≤ 2α+1/p but contains ≥ (1−2α)p points of ℓ.
  - A second-moment count shows any single h is good for at most an O(1/p) fraction of lines.
  - Group privacy then gives n ≥ Ω(log p / ε) for pure DP and Ω(min{log p, log(ε/δ)}/ε) for approximate DP.
  - This argument looks only at h, on a total VC-2 class, yet exceeds (v/α)log(1/α) = O(1) as p→∞ and δ→0. It is the Feldman–Xiao / Beimel et al. bound, stated for lines by Dharangutte–Sanyal (arXiv:2610.41980).
- **Weak decoders.** For P={0,1}^d in normalised Hamming distance and any constant 1/4 < r < 1/2, the 2r-packing number is O(1) by Plotkin, so Corollary 1 says nothing. The decoder is still informative: a radius-r ball has measure 2^{−Ω(d)}.
- **Missing parameter factor.** Item 1 caps the *sample complexity* at O((v/α)log(1/α)). Corollary 1 caps only log(packing number). Packing a v-cube gives Ω(v/(αε)) for small δ, which exceeds the claimed cap once ε ≪ 1/log(1/α). The cap needs a 1/(αε)-type factor and an argument.

The sentences saying a strong bound "**must** trace sample-level correlations without decoding the target from h alone" should be deleted or restricted to unique decoding. Clique number controls *integral* packings. Pure-DP-style bounds are governed by the *fractional* clique number (Alon–Moran–Schefler–Yehudayoff, COLT 2024), which is unbounded even for thresholds (VC 1).

## 4. Theorems 2 and 3

### 4.1 Privacy on non-realizable data holds
The specific worry was neighbours with K(S) ≠ K(S′).

- Substitution goes through S₀ = S∖{z}, with K(S₀) ⊆ K(S) ∩ K(S′). Candidates outside K(S₀) have total weight ≤ η₀·Z_surv *on every dataset*, because each is charged to a surviving parent of rank at least one lower. Realizability is never used.
- **One point changing a span does not cause a blowup.** If F ∈ K(S)∖K(S₀) and W = cl(A∖{x}), any x′ ∈ S₀⁺∩(F∖W) would give F = cl((A∖{x})∪{x′}) ∈ K(S₀) by exchange, a contradiction. So F gains only the removed copy of x over W. False positives only increase from W to F, which is the harmless direction. Hence err_S(F) ≥ err_S(W)−1 for arbitrary labels, duplicates, contradictory labels and loops.
- Composition constants are right: e^{2ε′}=e^ε and (e^ε+1)η₀=δ. Λ must be a function of the public n, as it is here.
- For k-unions, the preimage count C(k,s), the rank drop s, and (1+t)^k−1 ≤ 2kt are correct.

**Independent audit.** I wrote a separate implementation from closure operators, using the theorem's actual ε′=ε/2. It covered a graphic matroid with a loop and parallel edges, Fano with k=2, and U(3,7), at (ε,δ) = (1,.05), (.3,.3), (3,.5), (1,.9). Datasets were random with arbitrary labels, and every replacement of one record was tested in both directions. There were no violations. The maximum divergence was 0.0133 at δ=0.05 and 0.195 at δ=0.9.

### 4.2 Theorem 3.1: hypotheses to fix
- **Rank versus ambient dimension.** The theorem is for flats of a matroid *of rank d*. Subspaces of dimension ≤ d in F^D are flats of a rank-**D** matroid, so as stated the theorem gives D, not d, and "zero ambient dependence" does not follow. State it for *flats of rank ≤ d in a matroid of arbitrary rank*, with K(S) capped at rank d. The proof is unchanged, since parents have lower rank. `verify.py` already does this through `max_dim`. Using truncation instead would add the whole space X as a possible output and break properness.
- **ε ≤ 1 is needed.** As ε→∞ the stated bound tends to 0, contradicting Ω(d/α). Theorem 2's separate VC term was dropped. §6 advertises "all ε > 0", which is true only for privacy.

### 4.3 Theorem 3.2: sample bound not proved as written
Theorem 2's utility needs n ≳ v log(1/α)/α with v = O(kd log k), that is, kd·log k·log(1/α)/α. The claimed kd·log(k/δ+k/(αε))/(αε) has only a *sum* of logs. With ε, δ constant and k=1/α, the proof gives kd·log²k/α against a claim of kd·log k/α.

**Fix:** use the growth function directly. Π(2n) ≤ (2en/d)^{kd}, and double sampling needs n ≳ (kd·log(n/d)+log(1/β))/α, which solves to kd·log(k/α)/α. With this fix and ε ≤ 1, the stated bound is correct.

### 4.4 Presentation
- "No log d factor" is true, but in the usual regime δ ≪ 1/n the log(1/δ) term already exceeds log d.
- "Optimal" is unsupported for general matroids. For subspaces it can now be justified by Dharangutte–Sanyal's Ω(d·min{log p, log(ε/δ)}/(αε)), which is not cited.

## 5. Literature and novelty

I read the PDFs of the papers below. The 2026 arXiv items are recent preprints whose proofs I did not check.

### 5.1 The stated frontier is wrong
- **Stemmer–Tsfadia (arXiv:2611.39890), Theorem 1.1, in both v1 (29 Nov) and v2 (13 Dec 2026):** classes with VC ≤ 2 and Ldim ≤ L needing **n = Ω(L log L)**, even improperly, at δ ≈ n^{−1.1}. The document cites only the weaker Ω(log log log |C|), which is Theorem 1.2. Consequences:
  - "Squeezed to [Ω(d_L), O(d_L log d_L)]" is outdated. Worst case it is Θ(d_L log d_L), since the Moran–Yan bound is tight even at VC 2.
  - §5.3(i), removing log d_L in general, is answered **negatively**.
  - §5.3(ii), whether VC-2 complexity can reach Ω(d_L), is answered **affirmatively**.
  - The "or poly(d_L)" half of question 2 in §1 is already answered yes. That half is also not in NST's Open Question 2, which asks only about Ω(log|C|).
  - What remains open is the gap in terms of **log|C|** at bounded VC: log log log|C| versus log|C|.
- **Dharangutte–Sanyal, "New Lower Bounds for Private PAC Learning" (arXiv:2610.41980)** is not cited. It supersedes the Ω(d/(αε)) entry in the subspace row.
- **Alon–Moran–Schefler–Yehudayoff (COLT 2024, arXiv:2304.03996)** is not cited. It is the closest conceptual precursor to §3, with contradiction graphs and (fractional) clique numbers characterising approximate and pure DP learnability.
- The Moran–Yan, Lyu, Yan and NST citations resolve to real papers with the stated bounds. A NeurIPS **2026** listing turned up for Yan's paper, so please check the "NeurIPS'25" venue.

### 5.2 Novelty by result

| Result | Assessment |
|---|---|
| **Theorem 1a** | **Appears new.** I found no prior packing bound with a different distribution per concept. Alon et al. bound cliques of G_m by 2^m or poly(m), without using VC and without distributions, and I see no short derivation of 1a from that. This is the document's real contribution. A search cannot exclude folklore. |
| Theorem 1b | Likely new as stated, but routine: dyadic mistake tree plus GV code. |
| Corollary 1 | New, but much narrower than advertised (§3.3). |
| **Theorem 2** | **Not new in substance.** Moran–Yan Theorem 2 has the same weights, rank term, parent map and preimage count (B^t at gap t), and unconditional privacy. The differences are one-sided error stability instead of two-sided score preservation, and direct constants for substitution and large ε. |
| **Theorem 3.1** | **Incremental.** Moran–Yan Theorem 3 already gives d·log(1/(αεδ))+log(1/β) over αε for subspaces: proper, any field, same proof. Replacing span by cl is verbatim. I found no prior statement for general matroids. |
| **Theorem 3.2** | **Modestly new.** The preimage bound C(k,s) ≤ k^s fits Moran–Yan with B=k. However, their positives-only score fails here: spans mixing points of different flats create false positives. The one-sided relaxation is therefore actually needed. It improves on the generic O(d_L log d_L) route by log factors. |

The document credits Moran–Yan with "O(d) (subspace indicators)" but presents the mechanism itself as its own, under a nearly identical name. **This must be corrected**: attribute the mechanism to them and claim only the one-sided relaxation, the matroid setting and the k-unions.

## 6. `verify.py`

It needs numpy and scipy. All checks pass in a clean environment, in about 8 s, and the printed numbers match §7. Its coverage is weaker than §7 suggests:

1. The audit uses **ε′ = ε/3**, while Theorems 2–3 use ε/2. It tests a different, more private mechanism. (My audit at ε/2 also passes.)
2. "Exhaustive" is inaccurate. It tests 260 random pairs, and non-realizability is never checked.
3. Theorem 1a's recursion is not tested. Only the scalar inequality and small LP values are.
4. Lemma 1's conflict direction and the colouring claim are not tested. Both fail on 2- and 3-point domains.
5. There is no utility test for k ≥ 2, which is where the proof has a gap.

## 7. Required changes

1. Correct Lemma 1 (conflict ⇒ Δ > α) and use γ=α in Corollary 1.
2. Remove the χ(G_α) claims, or replace them with cover number / representation dimension.
3. Restrict the barrier to unique-decoding (integral packing) reductions. Discuss fractional packings and the lines example.
4. Rewrite the §1 and §5 frontier around Stemmer–Tsfadia Theorem 1.1.
5. Attribute the mechanism to Moran–Yan, and cite Dharangutte–Sanyal and Alon et al.
6. Restate Theorem 3 for flats of rank ≤ d, assume ε ≤ 1 for the sample bounds, and repair 3.2 with the growth function.
7. Align `verify.py` with ε′=ε/2.

With these changes, Theorem 1a and 1b with a correctly scoped Corollary 1 would make a sound short note. Theorems 2–3 belong in it as an extension of Moran–Yan.
