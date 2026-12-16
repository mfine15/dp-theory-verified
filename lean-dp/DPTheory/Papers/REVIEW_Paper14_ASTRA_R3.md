# Paper 14 · Round 3 Lean sign-off

**ACCEPT for the documented lower-bound scope.** Round 2 P1.2 is closed. Both models cover nonatomic standard Borel messages, including adaptive use of continuous histories. I found no regression in the other Round 2 findings.

Line references use [the Lean source](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper14_LDPHierarchy.lean) (L) and [the paper](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob16_book.tex) (T). The baseline is [Round 2](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/REVIEW_Paper14_ASTRA_R2.md).

## P1.2 · Standard Borel messages

There are zero occurrences of `[Fintype 𝒵]` or `[DiscreteMeasurableSpace 𝒵]`. Both protocol structures require only a measurable message space. The general propositions (L7510, L8317), staircase contractions (L7736, L8600), uniform bounds (L7845, L8686, L9168), prior-average versions and all six randomness wrappers use standard Borel messages. The blackboard results also use `Nonempty 𝒵` for disintegration. The sequential protocol already supplies a dummy value. Countable generation in the chain rule and clipping follows from standard Borel structure. The discrete space introduced at L3904–3906 is the finite **input** domain.

- **Blackboard (T98–110).** L3447–3579 use jointly measurable functions of the persistent tape and history, a product of user-specific tape laws, and Hamming privacy of the actual full transcript. L3768–3828 disintegrate the joint history/message law and normalize a jointly measurable density. Inside `transcriptLaw_eq_adaptivePi` (L3894), the induction at L4186 proves conditional factorization as integral identities. L5002 and L5356 derive prefix and joint bounds by measurable postprocessing, then prove the everywhere-defined density agrees with the raw derivative almost everywhere and has the correct marginal. Thus the fallback value 1 at L3712 does not change the law. L5564–5949 recover the actual prefix laws by induction. L7615–7627 use that equality in the KL argument. No positive mass assumption on singleton histories remains.
- **Sequential (T86–90, T492 onward).** L5957–5986 require measurable batch membership, pathwise disjointness and measurable local channels. L6160 proves equality to the i.i.d. mixture of fixed-data executions by separating previously active and current users. L2410 proves joint measurability of clipped densities and measurability of the resulting channels. L6770–6925 construct the simulation with the same batches and dummy symbol. Integrated TV telescoping (L3364) and expected participation (L6682) charge at most nδ. L3288 integrates conditional KL against the first process's prefix law, as used in both contractions.

## Nonatomic probe

[Real.lean](/tmp/P14R3i4ozJw/Real.lean) passed with **22 applications, exit 0, no warnings**. It uses ordinary Borel ℝ and Lebesgue measure restricted to [0,1], proving normalization and zero singleton mass. With n = 1, d = 8, L = 2 and ε = 1, one blackboard user publishes its tape and one active sequential user draws from that law. A second blackboard test at k = 2 echoes the first real from the history. Lean verified privacy and accepted the transcript identity and contraction for that echo protocol, where every particular first-round history is null.

The probe applies both data-law bridges, clipping, both general propositions and both staircase contractions. It specializes all twelve lower-bound variants through their privacy premises, including both kinds of coin wrappers with real-valued coins, and tests δ = 0 and δ = 1/100. Estimator measurability and accuracy remain explicit premises. These input-independent examples establish model and theorem applicability, with no claim that they solve the estimation problem.

## Round 2 regression checks

- **P1.1 and tapes.** L7168–7246 select a seed and independent estimator coin for prior-average success. L7876/7918, L8713/8751 and L9196/9235 take per-seed privacy and per-target integrated success, then apply the average bounds. Arbitrary measurable persistent tapes remain supported.
- **P1.3.** L7249–7327 retain full support, normalized prefix laws, the base law, a floor allowing zero and the extension-average spectral bound for a fixed test. Both hybrids are probability laws depending only on the first mₖ coordinates, with finite forward KL before real conversion. For g = max(ρ, exp(−ε)), the coefficients of exp(−ε)(exp ε − 1)² are nκ/(2g) and knκ/(2αg), with α = 1 at k = L and g otherwise (T311–323).
- **P2.1–5.** The sequential law bridge above remains exact. L663 retains the extended-real Bregman inequality for positive integrable densities. L1748 and L1962 give the round-specific and uniform Fourier bounds. L15–64 distinguish the lower bounds from the excluded upper bound, separation corollaries and SCO encoding.
- **Constants.** With D = choose(d − mₖ₋₁, q) and A = (exp ε − 1)², the pure bounds are 8L²D/(3A min(1, 2exp(−ε))) and 8L²D/(3kAC), where C = min(exp ε, 4exp(−ε)) sharpens to the sequential minimum at k = L (T137–146). L8872 and L9142–9145 retain 197/300 success and weaken 2401/5000 to 2400/5000, yielding 8L²D/(25 sinh²(ε/2)) (T484–488). The risk threshold stays strictly below 1/(8L²).

**Scope qualification.** Lean uses a common message carrier. Finitely many user/round-specific spaces can be represented by tagged values, though no separate encoding theorem is exported. As in Round 2, the seed wrapper can absorb a private curator tape only with privacy after fixing it (L7870–7875). There is no separate reduction for T98's extra data-free curator outside the n sampled users. The sign-off covers the stated Lean models.

## Verification record

```sh
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper14_LDPHierarchy.lean
```

Lean 4.37.0, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. **Exit 0, zero errors and zero warnings.** All 62 selected prints contained exactly the three allowed axioms. The gate at L9376–9399 ends at EOF with 580 declarations. Source inspection found no `sorry`, `admit`, custom axiom, `native_decide`, user-authored unsafe or partial declaration, opaque declaration, `implemented_by` or `extern`.

[Audit.lean](/tmp/P14R3i4ozJw/Audit.lean) independently enumerated the compiled module including private declarations, collected every declaration's axioms and walked local types and bodies to imported dependencies. It exited 0. The 580 distinct names match the fresh source gate. Of these, 493 use all three allowed axioms, 62 use only propext, 8 use propext and Quot.sound, and 17 use none. The union is exactly {propext, Classical.choice, Quot.sound}. No unsafe, axiom or opaque entries were found. The only partial entry was the compiler-generated `BlackboardProtocol.execPrefix._unsafe_rec`, included in the walk.

To limit shared-machine load, both temporary probes used a cached Paper 14 object from the [Fable Round 3 build](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/REVIEW_Paper14_FABLE_R3.md) documented for the same source SHA-256. The requested direct source check ran independently. No full-Mathlib replay was run.

| Input | SHA-256 |
| --- | --- |
| Lean | `ed460d9f3a97d2552b27678b5464ca44f91590cf7478b3f6eebca6398900ed47` |
| Round 2 | `c7ee9649125eff79fcbf18b1c61e21634328ea6229e9e770ba3bf73f9f37d092` |
| TeX | `dad9b40516c6e7978dc9ca9d31b5d9842afe6c84125ef9661e75318e39e1e9ba` |
