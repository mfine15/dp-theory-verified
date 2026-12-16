# Paper 04 | Round-2 Lean verification audit

**Verdict — ACCEPT.** All Round-1 P1 and P2 requests are resolved within the stated scope. No mathematical regression found. The uniform leading constant is unconditional. The exact finite Haussler specialization remains parametric.

## Verification evidence

I ran the requested command with Lean 4.37.0 on aarch64 Linux.

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper04_VCPacking.lean
```

Exit **0** with zero errors, warnings, proof holes or custom axioms. All 51 selected declarations reported exactly `propext`, `Classical.choice` and `Quot.sound`. These are standard Lean dependencies. The terminal gate reported

```text
Paper04_VCPacking automated axiom gate PASSED: 283 declarations checked; all axioms ⊆ {propext, Classical.choice, Quot.sound}.
```

The source scan found no `sorry`, `admit`, direct axiom declaration, unsafe declaration or native proof escape. L3990–4009 reject unsafe entries, disallowed direct or transitive axioms and an empty scan. In a second run via `lake env lean --stdin`, I appended an in-memory diagnostic that enumerated `env.checked.get.constants.foldStage2` and required every kernel name to appear in the gate's map. It exited 0 with `kernel entries 283, gate entries 283`. The check uses the installed imports and their axiom summaries. I did not rebuild the dependency tree.

## Round-1 findings

Line numbers use L for [the Lean module](Paper04_VCPacking.lean) and T for [the book](../../sources/prob04_book.tex). I used the [Round-1 audit](REVIEW_Paper04_ASTRA.md) to define the scope and regression checks.

### P1.1 closed — measurable domains

- **Lemma 1** (L1880–2148, T121–147). Boolean measurability means a measurable true set. The infimum ranges over the subtype of all measurable hypotheses. For finite measures dominated by any σ-finite μ, the two error integrals together dominate the integral of the smaller density on disagreement. The measurable selector takes the common label on agreement and the heavier density's label elsewhere, favoring the first target at ties. Its error sum attains the bound. Comparing the same infimum for μ and D₁ + D₂ proves independence. Both strict conflict implications follow, including the use of attainment at Δ = α.
- **Theorem 1a** (L2231–2466, T158–169). The VC bound quantifies over every labeling of every finite subset and agrees with the finite definition. Only the task list must be finite. Realized label profiles partition X into measurable cells. Representatives inject each shattered profile set into X without changing its size. Cell probabilities sum to one, and the integral of the minimum over a cell is at most the minimum of the two cell masses. Thus separation survives even when overlap strictly increases. Both VC zero and the unconditional constant 17 follow for arbitrary measurable X and unrestricted C.
- **Corollary 1 and P2.2** (L2517–2606, T268–277). The packing number is the extended nonnegative real supremum of finite separated cardinalities inside arbitrary P. Both interfaces require positive radius. Even at distance exactly 2r the open balls are disjoint. A single law Φ(h) cannot assign both probability above 1/2. Conflict follows directly on X, so no decoder transfer assumption is needed. The measurable interface takes probability laws on all ambient parameters, using accuracy and class membership only on P. For nonempty P one can extend by any one law off P. Empty P has packing number zero directly.

### P1.2 closed — fixed inputs and finite-domain PAC learning

- L2649–2765 explicitly separate fixed datasets at distance at most k and retain independent decoded success there. L2769–2836 construct the labeled law by weighting each tuple by the product of its marginal masses and prove normalization. Both learner predicates quantify over every class target and probability distribution, allow arbitrary Boolean hypotheses, and bound the joint probability of accuracy. [Defs.lean](../Defs.lean) L242–249 supplies normalization on every dataset and nonnegative budgets. The predicates require 0 ≤ β < 1 and, where applicable, δ < 1. The packing theorems impose 0 < α < 1/2.
- L2847–2971 implement the singleton, VC-one, two-target example at n = k = 1, ε = ln 3 and α = β = 1/4. The mechanism flips the label with probability 3/4, satisfies pure DP and succeeds on the opposite-label witnesses with probability 3/4. For **each** true task the sample integral equals 1/4. The theorem explicitly refutes pure PAC. The same accuracy failure also excludes approximate PAC at δ = 0.
- L2984–3150 apply [averaged group privacy](../Information.lean) L194–226 at distance n and sum disjoint events under a common reference law. The resulting bound is M(1−β−δₙ) ≤ exp(nε), with δₙ = δ Σ_{j<n} exp(jε) and zero slack in the pure case. The log rearrangement requires a nonempty family, positive ε and positive residual success. The approximate bound remains implicit in n. No localization below n is assumed. The VC ceiling independently bounds packing size as in T288.
- L3160–3304 preserve probability and privacy under bind. Integrating a uniform q > 1/2 guarantee over accurate hypotheses and then samples **derives** q(1−β) success. Only then is δₙ subtracted. These extra learner results cover finite discrete domains. The book's measurable Corollary 1 needs no learner.

### P2.1 and P2.3 closed — constants, interface and documentation

L1261–1275 explicitly label the arbitrary-θ recursion as parametric. L1564–1874 instantiate it at θ = 1/(1+ln(e/γ)) using the unsquared Sauer–Shelah bound. For x = ln(1/γ) > 0 the remainder is (15 + 2 ln(1+x))/x. Lean proves its right-hand limit as γ approaches zero and chooses γ₀ **before** quantifying over v, X, C and the tasks. L2472–2509 preserve this order on measurable spaces. This proves T332–336 uniformly, with γ = 1 handled separately by the nonasymptotic bound. The exact Haussler value of Kθ in T327–331 still requires a single-law estimate. Round 1 offered the uniform leading constant as an alternative, which this revision proves.

Everywhere-disagreement TV equalities are proved at L290, L324 and L2208. The sharpness range at L465–468 includes T147. L3588–3589 qualify the product VC claim by k ≥ 1 and cover k = 0. L3935 labels the selected prints and exhaustive gate accurately.

## Regression checks

The finite theorem retains constant 17 through γ = 1 (L1437–1562). Theorem 1b retains VC exactly one and size 2^⌊1/γ⌋ (L3561–3581), and VC exactly v with the real exponent v/(16γ) through γ = 1/6 (L3831–3930, T234–237). I found no other Lean callers of the renamed DP wrappers or changed decoder interface in the project.

Independent enumeration over three points, all Boolean labels and quarter-unit probabilities checked 14,400 ordered task pairs. The minimum error sum equaled overlap, both implications held at thresholds 0, 1/4 and 1/2, and profile coarsening increased overlap strictly in 2,220 cases and decreased it in none. An exact rational check of all four output events confirmed the factor-three privacy inequality for both the counterexample and ordinary randomized response. Reversing the flip probability to 1/4 gives true success 3/4 on both targets, a nonvacuous PAC example.

## Input SHA-256 digests

- Lean module `1d227d4fc9684551e510145f1c79aba427dbeee8b61dbf368c4f473e3a6e9356`
- Round-1 audit `40b50a868c51af2a698274c7f9d492b40701e85f6d20fc08591dc4964ea039c0`
- Book `af999397a451f2fc56a0b1502c5450faf5646c44d1348366d0878337faed83bb`
