# Paper 04 | Lean 4 and mathematical faithfulness audit

**Verdict — MAJOR REVISION for parity with the source paper.** The finite discrete packing results pass. The two substantive gaps are the passage to general measurable domains and the interpretation of the extra DP results as PAC guarantees. I found no unsound proof, custom axiom, vacuous core packing theorem, VC shift, or loss of the stated Theorem 1b exponent. The paper's Corollary 1 itself requires no learner. The PAC issue concerns the module's additional claims.

Line references below use **L** for [Paper04_VCPacking.lean](Paper04_VCPacking.lean) and **T** for [prob04_book.tex](../../sources/prob04_book.tex). The audit covers the entire module, including the auxiliary results and gate. T116 and T377 onward also describe boundary examples and companion learning algorithms. L16–48 selects core packing results. I have excluded those separate appendix projects from the verdict.

## Prioritized fixes

### P0 — No kernel or false-statement blocker found

Retain the proofs and terminal gate. The substantive findings below concern the strength and interpretation of what the kernel checked.

### P1.1 — Supply the measurable-domain reduction for the upper bound and decoder

**L16–25, 35–44, 62–112, 287, 323–338, 866, 1273–1282, 1332–1336, 1377–1383, 1510–1529 versus T66, 121–139, 158–169, 268–277.** The header acknowledges finite objects and L1373 explicitly says finite domain. The restriction persists throughout the main results. For instance, two measurable constant targets on the unit interval with Lebesgue probability have overlap one. The Lean upper theorem cannot take this input. A bound independent of domain cardinality does not by itself quantify over infinite domains. An arbitrary measurable decoder codomain does nothing to lift the input restriction. The PMF/TV bridge at L269–279 still uses finite discrete inputs.

**Concrete repair.** Keep the finite results. For each finite task list map each point to the vector of all selected target labels, retaining only realized vectors. This finite measurable partition gives pushforward probabilities and coordinate concepts. A shattered set of vectors lifts by choosing one original representative per vector, so VC cannot increase. On a disagreement cell B the integral of the minimum of the two densities is at most min(Dᵢ(B), Dⱼ(B)). Sum over cells. The finite overlap can increase, which is exactly the direction needed for T162. For the decoder, lift each finite hypothesis by composing with the label map. Its two errors are preserved exactly, so the original decoder applies. This also handles unrestricted class size without enumerating the class.

**Separate obligation for Lemma 1.** Coarsening alone does not give equality. For opposite constant targets and disjoint point masses the one-cell overlap jumps from zero to one. Use measurable Radon–Nikodym derivatives and the heavier-density selector at T143, proving the infimum and hence independence of the dominating measure. Alternatively refine the two-target partition by the density comparison and prove the lower bound for every measurable hypothesis. If the intended release is finite-only, state that qualification for all three results in the module summary and release claims.

### P1.2 — Separate fixed-dataset DP inequalities from PAC learning

**L1559–1590, 1592–1625, 1627–1672 versus T66, 266–281, 283–295.** Neither DP wrapper has a corresponding PAC theorem in T268–278. Both combine valid deterministic-input packing inequalities with an independent VC bound. Their names and learner descriptions invite a stronger interpretation. Four details matter.

- At L1570–1577 and 1603–1610 the datasets Sᵢ may bear no relation to Dᵢ or cᵢ, even in their labels. Accuracy is a lower bound on output mass for each chosen Sᵢ. There is no expectation over n independent labeled examples, no quantification over all realizable tasks, and no theorem extracting such witnesses from PAC accuracy. The only constraint linking samples is distance to S₀.
- L1572, 1605 and 1640 require probability mass one only at S₀. [Defs.lean](../Defs.lean) lines 211–249 explicitly distinguish measure inequalities from probability mechanisms. Even on one record, outputting a fixed law at S₀ and twice that law at the other input satisfies pure DP at ε = ln 2. Such a mechanism is not a randomized learner. Normalization at S₀ does rule out the globally zero mechanism.
- L1569, 1577–1579, 1602, 1610–1614 and 1650–1655 permit β ≥ 1, making the accuracy threshold zero and the privacy inequality trivial. For approximate DP the inequality is also uninformative if δₖ ≥ 1−β. The VC conjunct survives independently. No ε range is declared. For pure DP the self-edge and normalized S₀ already force ε ≥ 0. Approximate DP can absorb a negative ε with slack.
- L1648–1650 assumes postprocessed success separately. Even an always accurate learner followed by a decoder succeeding with probability 0.51 need not achieve 0.9 decoding success. For instance use a single task and send the remaining mass outside its ball. The majority premise alone gives a lower bound of (1−β)/2 after averaging, with no general guarantee of 1−β.

**Counterexample with valid probability laws and ordinary parameters.** Take X a singleton, both constant concepts, D₀ = D₁ the point mass, n = k = 1, α = β = 1/4, ε = ln 3, δ = 0. On input label b output the constant 1−b with probability 3/4 and b with probability 1/4. The largest event ratio is 3. Choose Sᵢ labeled 1−i and the reference dataset labeled 0. Both distances are at most one. Each accurate event contains just its target and the two events are disjoint. Both wrappers apply with success 3/4. On actual samples from either target the success is **1/4**. This disproves the PAC interpretation even after fixing normalization and budget ranges. It leaves the stated inequalities intact. Conversely ordinary randomized response with truthful probability 3/4 and correctly labeled witnesses satisfies both wrappers, so the premises are consistent.

**Concrete repair.** Name and document the existing statements as fixed-dataset packing lemmas, including the independent success premise for postprocessing. Add PAC corollaries using ProbPureDP or ProbApproxDP, 0 ≤ β < 1 and 0 ≤ δ < 1 where applicable. Use the labeled product distribution and expected accuracy for every target and distribution, allowing all Boolean output hypotheses. [Paper05_ProperPureDP.lean](Paper05_ProperPureDP.lean) lines 225–256 provide a local model. For k = n use [Information.lean](../Information.lean) lines 200–207 and 218–226 to average group privacy, then sum the disjoint events. Equivalently select a supported sample attaining at least the finite average for each task. For k smaller than n prove a separate localization guarantee. Require positive residual success before rearranging for a meaningful lower bound. State a decoder success parameter q > 1/2 if a quantitative postprocessing theorem is desired and carry q(1−β) through the bound. T288 explicitly limits the VC ceiling to packing size.

### P2 — Constants, interface and documentation

1. **L35–40, 707–711, 839–843, 1205–1218, 1270–1282, 1405–1423 versus T174, 189, 222–227, 321–364.** Label Proposition 1 as the parametric recursion only. To certify the paper's exact Kθ prove/import Haussler's single-law estimate and instantiate hpack. To recover just the uniform leading 2+o(1), the unsquared L707 bound suffices with θ = 1/(1+ln(e/γ)). Its extra log in the base contributes only O(ln ln(1/γ)) to the log per unit v. Formalize the limit uniformly in v. The existing constant 17 meets T166, with no claim to the sharper asymptotic constant.
2. **L1518–1529 versus T270–277.** Add a wrapper for arbitrary parameter sets defining the packing number as the supremum of finite separated cardinalities, with an appropriate extended codomain. Each finite subset is already covered. State r > 0 for the conventional interface. For r ≤ 0 the balls are empty and h = cᵢ is accurate, so only an empty index type can satisfy the premises.
3. **L245–249, 410–416, 1958–1960, 2303–2333.** The TV statement proves only ≤. Add the advertised everywhere-disagreement equality using L260–264 or mark it as an observation. Describe lower sharpness by α,η > 0 and α+η ≤ 1, which includes T147. The comment's η ≤ 1/2−α understates the proof. Qualify the product-class dimension comment by k ≥ 1 as in L1981. For k = 0 the domain is empty and VC is zero even when v > 0. Change the section title to “Selected axiom prints and exhaustive module gate.” Keep the gate last.

## Kernel and trust evidence

I ran the requested check in the project root with Lean 4.37.0, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, aarch64 Linux.

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper04_VCPacking.lean
```

Exit status **0**, no errors or warnings. All 29 explicit prints, including all nine requested names, reported exactly [propext, Classical.choice, Quot.sound]. The final output was

```text
Paper04_VCPacking automated axiom gate PASSED: 211 declarations checked; all axioms ⊆ {propext, Classical.choice, Quot.sound}.
```

- Whole-word grep for sorry, admit, axiom, unsafe, native_decide, implemented_by, extern, partial and opaque found only diagnostic strings at L2342, 2346, 2351 and 2355. A substring scan also found “admits” in prose, plural “axioms”, print commands and the local variable axioms. No forbidden declaration, escape or proof hole was found.
- L5–11 imports DPTheory, Mathlib and the axiom collector. L51 exposes the public section. L2335–2355 iterates the current module's second map without filtering by namespace or declaration kind. It rejects unsafe entries, rejects direct axioms outside the three-name list, checks each transitive dependency with Lean.collectAxioms and fails on an empty scan. There are no declarations after the gate.
- **Independent coverage check.** I piped the unchanged source followed by an in-memory diagnostic to `lake env lean --stdin`. The diagnostic enumerated `env.checked.get.constants.foldStage2`, required each kernel name to occur in `env.constants.map₂`, and printed the names. The kernel yielded 211 distinct names, the gate checked 211, and the difference between the source-name list and kernel list was empty. All 20 definitions, 40 lemmas, 23 theorems and 128 additional generated entries are covered. The separate 29 prints are a sample. The count guard alone would not prove completeness.
- The installed Lean.Util.CollectAxioms walks local types and bodies and uses exported axiom summaries for imports. This verifies reachable axioms under the installed Lean toolchain and imported artifacts. It does not rebuild all imports or audit unrelated imported declarations. The gate is an axiom check, not a general ban on every syntactic keyword. No Lean file was written.

## Line-by-line proof and statement crosswalk

| Lean lines | Paper lines | Audit result |
|---|---|---|
| 60–100, 155–244, 245–281 | 121–133, 153 | Real weights are nonnegative and sum to one wherever probability is needed. Error counts exactly mismatches, overlap uses the smaller mass only on mismatches, equal laws give ordinary disagreement. Triangle, scaling, symmetry, mass and TV estimates are sound. The PMF conversion checks finiteness before summing real parts. |
| 101–153, 1330–1370 | 66, 160–164, 172 | True support is injective. Shattering realizes every subset including empty and full. A differing pair shatters a singleton. Zero VC therefore forces at most one packed index without needing probability normalization. |
| 289–338, **lemma1_iInf_err_add_eq_disagreementOverlap** | 125–134, 143 | The selector chooses the heavier target on disagreement, including ties. L295–303 gives a uniform lower bound, L306–319 attainment, L328–338 boundedness and both infimum inequalities. All Boolean hypotheses are admitted. Nonnegative weights generalize the finite probability case. |
| 340–383, **alphaConflict_iff_disjoint_accurate** | 121–123, 135–145 | The iff at L365 is a direct set reformulation. The substantive strict implications are separately proved at L341 and L350. No illicit converse at 2α. Clique containment follows edgewise, though no graph invariant is defined. |
| 385–435 | 147 | Explicit normalized three-point split at equality gives no conflict. The two-point indivisible disagreement forces conflict arbitrarily close above α. |
| 439–568 | 153, 189 | The binomial estimate uses 1 ≤ v ≤ N. Shattered sample indices cannot repeat a domain point, so the trace VC bound survives sampling with replacement. |
| 569–706 | 189 | Product weights sum to one. Agreement has probability (1−err)^N. Strict separation and N ≥ 1 justify strictness even at the union-bound endpoint. Both orientations of a collision justify the factor two. |
| 707–860 | 153, 189 | N = max(v,⌈2 ln m/δ⌉) handles small samples. The log inequality for y = m^(1/v) yields ((4e/δ) ln(4e/δ))^v and then (4e/δ)^(2v). This is a proved, weaker substitute for Haussler. |
| 864–925, 926–1013 | 187–212 | Actual positive-part subtraction. The min identity bounds lost mass and the overlap inequality subtracts pivot disagreement. Maximum separated indices cover, inject into the class, and yield a nonempty largest cluster. |
| 1015–1100, 1103–1204 | 178–224 | The pivot is erased. Its mass lies between the positive current threshold and one before division. Triangle inequality gives diameter 2δ₀. Induction uses the shifted mass and overlap thresholds and the geometric sum. No recursion result is assumed. |
| 1205–1268, prop1_tight_peeling_bound | 321–358 | Correct floor and radius, strict terminal deficit 1−(T₀+1)(1−θ)γ < 0, including θ = 1/2. Parametric in K. |
| 1270–1328, **theorem1a_main_peeling_bound** | 174–224 | T = ⌈2/γ⌉ ≥ 2 and δ₀ = γ/(4T). All T thresholds exceed γ/2. Splitting off the last gives T−1 rounds with no natural subtraction bug. Conclusion ≤ 2K^(T−1) relaxes the proof's strict inequality. hpack concerns a single common law only, and is satisfiable even with K = max(2, card C). |
| 1372–1504, **theorem1a_universal_packing_ub** | 158–169, 224, 331 | No external packing premise. VC ≤ v suffices. L1418–1423 discharges the net estimate and invokes the θ = 1/2 schedule. With T₀ ≤ 2/γ, 4e/δ₀ ≤ 16e/γ² and ln K ≤ 8v ln(e/γ), the additive ln 2 fits in one more (v/γ) ln(e/γ). This yields exactly 17 and linear v, including γ = 1. No log of an empty index cardinality is needed. |
| 1508–1557, **corollary1_unique_decoding_barrier** | 268–281 | The same probability law Φ(h) serves all tasks. Open balls are measurable and disjoint even at distance exactly 2r. Two strictly greater than half probabilities contradict mass one. Conflict gives strict overlap above α, weakened correctly for the upper theorem. Pseudometrics suffice. This proves the finite separated-subfamily step. |
| 1559–1590, **dp_pac_packing_barrier_pureDP** | 266–278, 288 | Accuracy sets are measurable by discreteness. Pairwise conflict implies disjointness. Information.lean 109–120 gives M(1−β) ≤ exp(kε). The second conjunct uses no privacy. See P1.2. |
| 1592–1625, **dp_pac_packing_barrier_approxDP** | 266–278, 288 | Information.lean 176–189 yields M(1−β−δₖ) ≤ exp(kε) with δₖ = δ Σ_{j=0}^{k−1} exp(jε). The sum is empty at k = 0 and δ = 0 recovers the pure expression. No extra factor of M or missing term. |
| 1627–1674 | 270–277 | Measurable bind preserves the DP inequality and probability at the reference input. The separate decoded-event premise feeds group privacy. The universal decoder feeds only the ceiling. |
| 1678–1780, 1782–1824 | 241–245, 375 | Integer node formula, prefix bounds, parity cancellation, path length k, mass 1/k and threshold u < t agree. Two ordered points cannot realize only the larger as true. Thresholds 0 and 1 shatter node 0 when k ≥ 1. |
| 1826–1927, 1931–1952, **theorem1b_vc_one** | 236, 241–243, 375 | The first differing bit supplies a shared node u with t₁ ≤ u < t₂ in integer coordinates. The common mass gives at least 1/k. The cardinality equality alone is automatic for Fin, but positive separation forces distinct concepts. Exact size 2^⌊1/γ⌋ holds up to γ = 1, where k = 1. |
| 1954–2033, 2034–2088 | 245, 255–257 | The full product class has VC exactly v by pigeonhole and a shattered transversal. The code need not itself have VC v. Mass is 1/(vk) per path point. Overlap is at least Hamming distance divided by vk. |
| 2089–2194 | 247–255 | Maximum cardinality implies maximality and covering. Integer (v+1)/2 is ⌈v/2⌉. Slicing by changed coordinates bounds each ball by 2^v q^(⌈v/2⌉−1), sufficient for both parities. |
| 2195–2299, **theorem1b_general** | 234–257, 369–373 | k = ⌊1/(2γ)⌋ ≥ 3. Squaring and positive cancellation give `card(W)² ≥ 2^((k−2)v)`. The comparison (k/2−1) ≥ (k+1)/8 > 1/(16γ) gives the full real exponent, without integer truncation. Distance gives overlap ≥ 1/(2k) ≥ γ. At γ = 1/6 and v = 1 the exponent is 3/8 and the code has at least two words. |
| 2301–2355 | — | Module closure, selected printouts, exhaustive gate as verified above. |

## Edge cases and independent checks

[Mathlib Shatter.lean](../../.lake/packages/mathlib/Mathlib/Combinatorics/SetFamily/Shatter.lean) lines 43, 189 and 193 define exact trace shattering and the natural supremum of shattered cardinalities. There is no successor offset. The empty family shatters nothing and receives zero by the empty supremum. A singleton shatters the empty set only and also receives zero. Empty C forces empty indices by membership. Empty X supports no normalized distribution, so it too forces an empty probability-task family. Empty indices are harmless. For a nonempty decoder example take the singleton domain and two opposite targets, centers 0 and 2 in the real line, r = 1 and a deterministic decoder returning the center of the hypothesis label. This exercises the equality boundary in the separation condition.

As a secondary check I independently enumerated all 14,400 ordered pairs of tasks on three points with probabilities in quarters, all eight hypotheses, and thresholds 0, 1/4 and 1/2. The infimum and both implications passed. All 256 binary classes on three points satisfied VC zero iff size at most one. Across depths 1 through 9, all 174,251 unordered distinct leaf pairs had exactly one shared disagreement node. All paths had the claimed size and range. These checks supplement the Lean run.

Audited SHA-256 digests

- Lean `59010df6461a3b2ad9d76189bfec33476f50c56488a6a8f70502a5f20e3afe78`
- TeX `af999397a451f2fc56a0b1502c5450faf5646c44d1348366d0878337faed83bb`
