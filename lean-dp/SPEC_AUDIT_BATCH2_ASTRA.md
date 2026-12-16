# Batch 2 | Statement-only SpecAudit

**One fail, five passes with scope notes, one full pass for the displayed claim set.** The most consequential gap is Paper 01. Its advertised polynomial-time release still needs three mathematical inputs and an implementation bridge. The 144 printed headlines divide into 102 U and 42 C. These counts describe the statements, not independent proof obligations.

## Evidence and decision rule

I used the [index](SPEC_LEDGER.md), [Core ledger](spec_ledger/DPTheory_Core.md), seven paper ledgers and seven corresponding target texts. I used Batch 1 for rubric and format only. References in the discussions are TeX lines unless identified as ledger lines. This audit accepts the supplied dump as evidence without rebuilding, inspecting proofs or verifying hashes. Section 5 names cannot establish theorem types. Inferred arguments, generated helpers and ellipses can conceal important details even in expanded sections. Missing evidence is recorded as unverified.

* **UNCONDITIONAL (U)** means the stated result within its mathematical domain. Ordinary admissibility, regularity, numerical ranges and definitions of the class being bounded remain in force. A lower bound against all private successful learners need not exhibit a successful learner. A dichotomy or equivalence need not assert either side.
* **CONDITIONAL ON EXPLICIT PREMISE (C)** marks an input theorem, quantitative guarantee or realization needed for application, including supplied privacy, sensitivity, analytic bounds and reduction assumptions. The register names those inputs. C can match a conditional paper theorem exactly. No implication adds an axiom.
* **PASS (FAITHFUL & NON-VACUOUS)** applies to the principal claims represented in the register with substantive tests. **PASS WITH EXPLICIT SCOPE NOTE** limits credit to an identifiable narrower result or model. **FAIL (SPEC DEFECT — MUST FIX)** flags a material gap in a claimed result itself. No verdict extends to unprinted paper sections. The table abbreviates these as Pass, Scope and Fail.

## Shared checks

| Module | U | C | Witnesses | Controls | Compiler helpers | Verdict |
|---|---:|---:|---:|---:|---|---|
| Paper01_TwoTroppSoS | 7 | 13 | 4 | 3 | 0/0/0 | Fail |
| Paper03_CompFDP | 8 | 12 | 6 | 5 | 1/6/1 | Scope |
| Paper04_VCPacking | 18 | 2 | 3 | 4 | 0/0/0 | Pass |
| Paper05_ProperPureDP | 20 | 0 | 3 | 3 | 0/0/0 | Scope |
| Paper08_TurnstileCountDistinct | 11 | 9 | 7 | 5 | 2/1/2 | Scope |
| Paper09_MatrixFact | 23 | 1 | 7 | 4 | 0/3/0 | Scope |
| Paper14_LDPHierarchy | 15 | 5 | 3 | 3 | 0/1/0 | Scope |
| **Total** | **102** | **42** | **33** | **27** | **3/11/3** | |

For **each** row and all four Core sections the reported transitive union is exactly {Classical.choice, Quot.sound, propext}. Individual integrity rows agree with the index. Counts for sorryAx, custom axiom, opaque, user unsafe, user partial, extern and user implemented_by are all zero. Compiler columns give unsafe ctorIdx._impl / partial _unsafe_rec / implemented_by ctorIdx, with 0/0/0 in Core. The index reports no separate compiler extern category. The witness gate records presence only.

[Core definitions](spec_ledger/DPTheory_Core.md#L30) use Hamming distance ≤1 for substitution and equality or one multiset insertion either way for add/remove. Stream relations are separate. PureDP and ApproxDP compare ordered adjacent pairs on all measurable events with factor exp ε and additive 0 or δ. Empty adjacency, zero measures or indiscrete observations can defeat the intended test. ProbPureDP and ProbApproxDP add unit mass at every input and nonnegative budgets. Check δ<1 separately. Ordinary PMFs and probability kernels can also supply normalization.

[Tradeoffs](spec_ledger/DPTheory_Core.md#L146) take an infimum of type-II error over measurable [0,1] tests with bounded type-I error. FDP uses (M y,M x), so order matters for asymmetric relations. ProbFDP adds mass and IsValidTradeoff, requiring antitonicity, convexity and 0≤f(t)≤1−t on [0,1]. It allows zero and the discontinuous example f(0)=1, f(t)=0 for t>0. Paper 03 explicitly adds continuity for its canonical products. [ProbZCDP](spec_ledger/DPTheory_Core.md#L214) adds mass and ρ≥0 to Rényi bounds rρ for every r>1. Failed absolute continuity or infinite integral gives infinity there. The branch at r≤1 cannot certify KL. None of these predicates alone enforces observability of a particular statistic, time order or computational complexity.

## 01 · TwoTroppSoS — FAIL (SPEC DEFECT — MUST FIX)

[Target](sources/prob01_book.tex#L145) lines 145–195. The four contraction estimates are U. The width uses independent standard coordinates scaled by √W, nonempty scopes of size ≤ 2r+1 and a normalized PSD moment matrix indexed through 2r with symmetric-difference consistency. This matches degree 4r and the 14 and 20 bounds. **C** on G (finite real Grothendieck rounding with a common constant < 1.783) and T (rectangular Gaussian series expectation with both variance sums and log of summed dimensions). The notation ‖·‖ alone does not identify the hidden matrix norm instance. XOR allows repeats and even smaller scopes, so specializes to the target. It gives the 196π threshold, deterministic soundness and the probability bound, with an extra implication for any approximation in [alg, alg+ε/2]. No timed SDP solver is produced.

**U** for the PMF query and ideal Hamming ApproxDP. **C** for accuracy and bundled release on G, T and B (one-sided Gaussian concentration about the mean for every finite Euclidean L-Lipschitz function). Sample thresholds precede simultaneous accuracy over every database, parity and marginal. The specialization really has n(d)/d → 0 for ε=1, α=d^(−1/10), β=d⁻² and δ=exp(−log²d). General privacy types use bare inequalities. The construction has a zero-output fallback below boostNPriv and a mapped transcript otherwise. Finding a dense-sequence index by Nat.find supplies no bit bound. The TV transfer assumes the approximation. Supply those three analytic results and a finite sampler, projection, rounding and cost certificate to support the polynomial-time claim.

The uniform d=2 width example includes a feasible point but assumes G,T. The 25,000 repeated two-variable clauses test alg ≤ 1 at confidence 1/2, outside d≥k and ε<1/2. The n=1 ProbApproxDP example hits the constant fallback. Even at n=10¹² the conditional d=2 example uses α=1, outside the target, with no three-coordinate query. Zero nonempty Fourier coefficients already suffice for all parities and marginals at that tolerance. Test d≥3, α<1/2 and a genuine triple. Controls correctly separate zero mass from normalized privacy, reject deterministic parity for δ<1 and exclude constant 2 from the relaxation.

## 03 · CompFDP — PASS WITH EXPLICIT SCOPE NOTE

[Target](sources/paper2_comp_fdp_book.tex#L95) lines 95–137, 660–665, 717, 876 and 936. The main tensor result is a substantive composition implication. It treats one sequence of ordered neighboring worlds as two adaptive PMF families P,Q. CompFDP binds a negligible nonnegative slack **after** the observer and before κ and α, as required for that sequence. It imposes neither adjacency nor mass itself. Here the transcript has mass, and one must specialize to each sequence and swap for the reverse direction. A single bound across worlds in the paper implies the required within-sequence bound. The converse is not supplied. Use common-width bit strings with padding and kernels extended to all prefixes for variable alphabets. The type does not itself enforce total polynomial bit length or uniform PPT.

* R requires for every deterministic polynomial-size circuit family one negligible slack uniform over all rounds and histories, even unreachable ones, in the scalar acceptance inequality. The full observer conclusion allows randomized mixtures of bounded circuits. S requires exact measurable Q suffix circuit samplers with polynomial sum of worst-case sizes, leaving the first round free. A instead assumes a cost model with bounded false and polynomial threshold overhead, exact Q suffix samplers, complement closure, and randomized observer realizations whose fixed-coin suffix costs are bounded by polynomial observer plus suffix budgets.
* Polynomial k and continuous valid curves with a common polynomial log-inverse modulus are explicit for general composition. GDP and symmetric ε,δ specializations use parameter bounds instead (ε,δ nonnegative, δ=1 can be trivial). The modulus tests f(0)−f(exp(−R)) for each inverse-polynomial tolerance. The tensor uses product canonical experiments with CDF 1−f on [0,1]. Gates are counted by list length. DagWF defers to a generated helper, so the printout alone cannot check every wiring detail. The extraction lemmas are U as implications about a score gap exceeding γ, under the displayed modulus and sample thresholds. They do not assert that a gap exists. Neither the general scheduled appendix nor PPT compilation follows just from these types.

The κ+1 one-bit examples really use RandPolyBoolCircuits, a fair P and a Q whose later bias flips with the first bit. They test log 2 with δ=0, μ=1 and heterogeneous 1,2. The f and ε,δ examples overlap. The finite bathtub example checks optimality and two-step pullback. **C** separately for the unbounded-second-round control on perfectly correct PKE and negligible first-view advantage for every member of the chosen O₁, with the second wire available to O₁₂. The second stage chooses a compatible secret key by existence, with no search algorithm in the type. Nonuniform IND-CPA and a PPT first implementation must come from outside. The closed example publishes b and w XOR b. Each coordinate alone hides w, but a constant-size AND/OR/NOT circuit computing XOR recovers it. This cannot witness security against polynomial circuits. Decryptability exposes the transcript, plaintext fails with the output wire, deterministic transcripts fail both circuit curves and zero mass fails ProbApproxDP. The encryption caveat does not undermine the main composition result.

## 04 · VCPacking — PASS (FAITHFUL & NON-VACUOUS)

[Target](sources/prob04_book.tex#L154) lines 154–164, 234–236, 268–273 and 321–334. **U** for the principal packing theorems and decoder barrier. The two generic peeling lemmas take a common-distribution packing bound, but the final VC bounds discharge that input. For measurable concepts, overlap integrates the minimum of the two densities against D₁+D₂ on disagreement. Finite shattered sets control VC on arbitrary measurable X. The index is finite, as in the target. VC zero gives at most one, otherwise the exponent is 17(v/γ)log(e/γ), with the sharper asymptotic threshold chosen after η and before domain, v and tasks. The lower constructions have exact VC, 2^⌊1/γ⌋ for v=1 and at least 2^(v/(16γ)) for γ≤1/6. The measurable decoder must succeed strictly above half on every accurate measurable hypothesis, with measurable open balls and probability laws. Packing takes the supremum over finite 2r-separated subsets.

The additional PAC claims use finite discrete samples and hypotheses, normalized Hamming privacy and iid labeled sampling for every concept and distribution. Conflict excludes every common accurate hypothesis, including improper ones. Fixed samples within k of a center only give a fixed-sample bound. The PAC log bound needs positive ε and positive residual success after δ∑exp(jε) for j<n, with q>1/2 multiplying success for decoding. A positive logarithm needs the product with packing size to exceed one. These results do not certify the separate structural learner extensions at 471 and 553.

Four tasks at VC one actually have overlap ≥1/2. The VC-two witness bounds a set's cardinality only, omitting membership and separation, which the general headline itself supplies. The one-sample randomized response learner achieves 3/4 at ε=log 3 and α=1/4 with a positive lower bound, though the witness prints no decoder. Its reversed example succeeds on selected samples but achieves only 1/4 iid. Zero mass, leaking ERM and VC-zero two-task controls address distinct failure modes.

## 05 · ProperPureDP — PASS WITH EXPLICIT SCOPE NOTE

[Target](sources/prob05_book.tex#L109) lines 109–131, 180–188, 233–247 and 276–279. **U** for the leading double-log floor, dichotomy and point separation. FinDist enforces finite support, nonnegative weights and unit sum, exactly the target convention. Error balls depend on finitely many evaluations. Output is a subtype of Bool-valued functions with no freely chosen output σ-algebra in the signature, consistent with the evaluation σ-algebra. Proper means H=C. The learner explicitly joins probability and Hamming PureDP on all samples with iid success for every c,D. It does not itself enforce legal ε,α,β or kernel measurability in the sample. On arbitrary measurable X the integral is against a finite atomic sample law. Use discrete X for the positive results and the iff, where the class is nonempty. This allows uncountable X. Cover δ is success mass, unrelated to approximate privacy.

The column/class estimates use a finite separated set of representatives or finite C and k′=log(1/δ) with an extra log(2k′+4log 2+2) term. They do **not** give the fixed additive losses at 180. For L=log log |C| the floor subtracts 2log(L+(log(2L+4log 2+2)+log 2+2)/2) plus the entropy constant. This preserves the leading term but the inner correction grows beyond 2.2. The learner version compares to nε+log(1/(1−β)). The stronger α<1/4 cover variant drops the squared margin loss. Domain-floor names in the index supply no types. Do not infer LP duality, sharpness by augmented points, derandomization, phase transition or the later graph results.

The improper sample size precedes X or N. For every requested lower threshold M one N works against **all** proper sample sizes and learners while admitting the common-size improper learner. On ℕ there is a genuine existential/impossibility pair and a finite proper comparison. At ε=1, α=β=1/4 the four-hypothesis learner exists at n=29, but the universal floor's left side is approximately −4.94, giving no positive test. POINT₄ instead forces n≥log 3. Controls rule out zero learner/cover, a deterministic sample-point leak and even a normalized single-atom cover for two points at positive coverage.

## 08 · TurnstileCountDistinct — PASS WITH EXPLICIT SCOPE NOTE

[Target](sources/prob10_book.tex#L97) lines 97–128, 250–263, 370–377 and 563–579. **U** for the two-phase result. Unit signed updates and no-ops allow arbitrary cumulative signed counts. The public suffix is fixed before comparing private prefixes. The two Gaussian vectors and reconstruction can see the whole suffix. The bound controls any failure among all Phase-2 times simultaneously, in either presence mode, with the stated quarter power and logs. It does not give a causal mechanism for unknown future public updates. Add/remove changes one slot against a no-op, replacement uses Hamming. The latter costs 2ε and (1+exp ε)δ, which can exceed one. Rebudget before claiming meaningful replacement privacy. Checkpoint item adjacency even allows partial changes of one item's slots in either direction, hence covers full erasure. Checkpoint rates have additive 1 and 2, respectively. Their replacement versions assert event privacy.

**U** for equivalence of the printed predicates, **C** for applying the concrete reduction to an oracle. In both directions a positive saving exponent precedes ε,β,d. The constant precedes ordered small-type U and T≥2, then one online private mechanism must work for every valid stream. β<1 omits only the trivial endpoint. Strict validity requires every prefix nonnegative on both sides for privacy and on the tested input for accuracy. Online means equality in law of whole projected output prefixes for all matching input prefixes, even invalid ones. This is distributional causality on finite real transcripts. No efficient implementation follows. **Print limitation** at [726](spec_ledger/Paper08_TurnstileCountDistinct.md#L726) and [774](spec_ledger/Paper08_TurnstileCountDistinct.md#L774) — the inferred domain of ∃ M is invisible. Expose Fin ⌈T^(1/3)⌉ to verify the central core size. Neither iff supplies a positive saving.

The strict-only example exposes the invalid-input loophole. An insertion versus no-op tests both sensitivity bounds. The two-phase example has count two at time three, but at T=4 its error allowance is about 1,683. The checkpoint allowances are about 20.74 and 10.16. Zero output suffices in all three. Named checkpoint online clauses are separate from existential guarantees. The equivalence example specializes three iff statements and excludes c′=1 only. The deconvolution example has expectations 0 and 1 and variance 3, and the four-step parity example includes step privacy and a strict numerical bound. Controls reject both zero laws, rule out exponent one, assert existence of a non-online map without identifying it, and show that exact online count fails privacy. Add a useful-error instance below half the possible count range.

## 09 · MatrixFact — PASS WITH EXPLICIT SCOPE NOTE

[Target](sources/prob11_book.tex#L184) lines 184–190, 239–248, 273–289, 353–381, 449–474, 707–721, 746–754, 828–846, 976–993 and 1190–1197. **U** for linear realization and the central separation. State recursion has zero endpoint dimensions, bounded intermediate dimensions, same-time feedthrough and equality for every input. Cuts take future rows against past columns. The two directions give a rank lower bound for every realization and attainment for causal M, avoiding an empty infimum. Mode II correctly constrains only L. Identity L always gives feasibility. The costs use maximum row or RMS row norm times maximum column norm. The block result quantifies over ordered nonempty row blocks, nonempty J, arbitrary R and positive scale, with both bias normalizations. The printer hides the subtypes in submatrix calls and the Gram argument behind eigenvalues₀, limiting verification of the exact singular-value ordering and slices.

The interleaved bounds use T₀=2r⌊T/(2r)⌋ and recover T₀=T in the paper. Taking B_bin equal to the finite maximum realizes the target binary bias bound. The single-workload construction fixes r before all s≤r/2. The unconstrained upper bound suffices for separation but does not state equality with both prefix optima. The block example gives the two exact infima and state lower bounds, without the matching constrained upper bound or universal all-s construction. The Mode I feasibility obstruction at 4s+2≤T and the two-factor bias barrier are substantive. The displayed register does not establish every inclusion, modulated, HODLR or nonlinear extension.

**U** for positive-measure moments on [0,1] and logarithmic-state exact factors. The general cost bound is **70,000 Hₐ**, far weaker than <12 Hₐ or the sharpened <8 Hₐ. Single-pole (0<β≤1) and prefix results give 11 and 37.4, and sliding windows give 11H_w versus <8H_w. Existence for each T,w does not bind one filter before all T. **C** for applying the real-coefficient envelope lemma. Its analytic hypotheses support the cost and relative state inequality, without a general complex McMillan-degree conversion or explicit H² intermediate bound.

Concrete dimensions 1 and 4, a state-zero identity approximation to prefix sums, exact prefix filters, a geometric sequence with identity filter, exact block costs, nonbanded prefix and window examples exercise real cases. The T=8, s=1 separation test only gives lower bounds 0.5 and 0.25 against an upper bound about 1.69, so proves no strict gap by itself. A stronger test from the r=2s headline is T=4096, s=1, where even the Frobenius lower bound about 5.657 exceeds 1+log(2048)/2. The four-step Gaussian release has unit variance, single-coordinate change ≤1, ProbZCDP at 1/2 and total squared error in expectation 10. General deterministic cost bounds do not themselves calibrate arbitrary DP releases. Zero variance forces R=0 for encoder privacy or LR=0 for release privacy. Zero measure and noiseless prefix controls close the other obvious loopholes.

## 14 · LDPHierarchy — PASS WITH EXPLICIT SCOPE NOTE

[Target](sources/prob16_book.tex#L80) lines 80–150, 165–171, 309–327, 482–488 and 526–558. **U for the staircase lower bounds only.** Sequential batches are measurable, adaptive and disjoint along each path. The model uses probability kernels, independent same-round sampling and a fixed inactive symbol. It checks every input pair at every history, even for inactive kernels which may be set constant. Blackboard privacy is Hamming PureDP of the actual full execution pushed forward from independent persistent user coins. It does not freeze other users' messages. Message spaces are standard Borel, with one common alphabet (encode heterogeneous spaces separately), not restricted to finite messages. A separate private-coin curator is not explicit. Public-coin versions require privacy for each seed and integrate success, with separate probability laws and measurability for estimator coins.

F consists of finite normalized prefix-dependent laws, positive reference at truncation zero, common lower density ratio ρ and the κ second-moment inequality over every prefix extension and test. Both generic hybrids take F. The staircase contractions supply the specialization without that input and explicitly exclude infinite KL before converting to real. The single-user statements alone use real-valued KL conversions and the approximate one already assumes bounded densities. The final approximate lower bound takes actual approximate channels, δ≥0 and nδ≤1/100.

For L≥2, d≥4L, 1≤k≤L, ε>0, the target ranges over injections. The Walsh regression, joint density and uniform squared prediction error match. One protocol and estimator precede all targets, with measurable strict error <1/(8L²) and success ≥2/3, or the separately stated prior average. Writing N=choose(d−(k−1)(q−1),q), q=⌈L/k⌉, the pure sequential floor is 8L²N/[3 min(1,2exp(−ε))(exp ε−1)²]. Blackboard adds k to the denominator and replaces the minimum by min(exp ε,4exp(−ε)) except at k=L. Approximate sequential gives 8L²N/[25 sinh²(ε/2)]. No displayed upper protocol at the stated sample size establishes the other half of the hierarchy or the ReLU SCO extension.

At d=8, L=n=2, ε=log 3, the one-round blackboard and two-round sequential randomized responses pass privacy and rule out uniform success for every deterministic estimator. The latter hits nδ=1/100 but is already pure. Both use only the label, whose marginal is fair for every injection, so the impossibility examples are particularly easy. The clipping test uses a pure channel too, gives a variance bound and TV approximation, and prints no separate Bregman inequality or normalization of the clipped law. A channel that needs positive δ and a successful learner would test the missing regimes. Controls reject zero mass and deterministic label disclosure in both models.

## Register of all 144 displayed headlines

Links point to declaration headings in the supplied ledgers. Letter abbreviations for premises are local to the corresponding module discussion. Witnesses and controls are assessed separately above.

### 01 · [4 witnesses](spec_ledger/Paper01_TwoTroppSoS.md#L1383) · [3 controls](spec_ledger/Paper01_TwoTroppSoS.md#L1444)

| Printed headline | Status | Additional input for C |
|---|:---:|---|
| [`contraction1_row_variance`](spec_ledger/Paper01_TwoTroppSoS.md#L898) | U | — |
| [`contraction2_col_variance`](spec_ledger/Paper01_TwoTroppSoS.md#L911) | U | — |
| [`contraction3_mixed_col_norm`](spec_ledger/Paper01_TwoTroppSoS.md#L924) | U | — |
| [`contraction4_mixed_row_norm`](spec_ledger/Paper01_TwoTroppSoS.md#L938) | U | — |
| [`theorem1_uniform_weighted_sos_width`](spec_ledger/Paper01_TwoTroppSoS.md#L952) | C | G + T |
| [`theorem1_k3_bound`](spec_ledger/Paper01_TwoTroppSoS.md#L971) | C | G + T |
| [`corollary1_semirandom_odd_k_xor`](spec_ledger/Paper01_TwoTroppSoS.md#L987) | C | G + T, plus a pointwise upper approximation for the rounded clause |
| [`corollary1_k3_bound`](spec_ledger/Paper01_TwoTroppSoS.md#L1021) | C | G + T, same approximation clause |
| [`zcdp_to_approxDP`](spec_ledger/Paper01_TwoTroppSoS.md#L1052) | C | Probability laws and ZCDP at ρ |
| [`pureDP_to_zcdp_pmf`](spec_ledger/Paper01_TwoTroppSoS.md#L1063) | C | PureDP on symmetric adjacency for discrete finite PMFs |
| [`approxDP_of_tvProb`](spec_ledger/Paper01_TwoTroppSoS.md#L1075) | C | ApproxDP of reference law and uniform TV bound between probability laws |
| [`queryDraw_pureDP_and_zcdp`](spec_ledger/Paper01_TwoTroppSoS.md#L1089) | U | — |
| [`theorem2_zcdp_budget_and_approxDP_conversion`](spec_ledger/Paper01_TwoTroppSoS.md#L1112) | C | Displayed total ZCDP budget and uniform TV ≤ δ/(2(1+exp ε)) for rounding |
| [`theorem2_boosting_median_accuracy`](spec_ledger/Paper01_TwoTroppSoS.md#L1144) | C | Weighted ramp loss ≤ 1/4 at every round, median condition for decoding |
| [`boostingMech_approxDP`](spec_ledger/Paper01_TwoTroppSoS.md#L1184) | U | — |
| [`rademacher_contraction_sup_aux`](spec_ledger/Paper01_TwoTroppSoS.md#L1205) | U | — |
| [`boostingMech_accuracy`](spec_ledger/Paper01_TwoTroppSoS.md#L1233) | C | G + T + B |
| [`theorem2_odd_k_marginals`](spec_ledger/Paper01_TwoTroppSoS.md#L1269) | C | G + T + B |
| [`theorem2_vadhan_7_9`](spec_ledger/Paper01_TwoTroppSoS.md#L1313) | C | G + T + B |
| [`theorem2_vadhan_7_9_sublinear_o_d`](spec_ledger/Paper01_TwoTroppSoS.md#L1351) | C | G + T + B |

### 03 · [6 witnesses](spec_ledger/Paper03_CompFDP.md#L1695) · [5 controls](spec_ledger/Paper03_CompFDP.md#L1816)

| Printed headline | Status | Additional input for C |
|---|:---:|---|
| [`binary_observer_tradeoff_iff`](spec_ledger/Paper03_CompFDP.md#L984) | U | — |
| [`binary_observer_epsDelta_iff`](spec_ledger/Paper03_CompFDP.md#L1002) | U | — |
| [`approxDP_iff_binary_observer_epsDelta`](spec_ledger/Paper03_CompFDP.md#L1026) | U | — |
| [`tradeoffFn_bernoulliMixKernel_le`](spec_ledger/Paper03_CompFDP.md#L1045) | U | — |
| [`bathtub_isGreatest_expect`](spec_ledger/Paper03_CompFDP.md#L1067) | U | — |
| [`horizontal_shift_threshold_extraction_tight`](spec_ledger/Paper03_CompFDP.md#L1082) | U | — |
| [`horizontal_shift_threshold_extraction`](spec_ledger/Paper03_CompFDP.md#L1120) | U | — |
| [`uniform_mc_threshold_extraction`](spec_ledger/Paper03_CompFDP.md#L1151) | U | — |
| [`backward_canonical_pullback`](spec_ledger/Paper03_CompFDP.md#L1182) | C | Statistical tradeoff domination at every prefix |
| [`exact_k_round_hybrid_dichotomy`](spec_ledger/Paper03_CompFDP.md#L1199) | C | Measurable randomized realization of every real suffix score |
| [`bounded_class_k_round_tensor_composition`](spec_ledger/Paper03_CompFDP.md#L1249) | C | Complement closure, suffix-score realization, threshold closure, uniform round inequality with ν ≤ (1−θ)γ |
| [`abstract_class_poly_round_composition`](spec_ledger/Paper03_CompFDP.md#L1306) | C | Complement closure, suffix realization, closure under polynomial threshold selections (including false), round privacy and modulus |
| [`poly_round_comp_fdp_composition`](spec_ledger/Paper03_CompFDP.md#L1357) | C | Abstract cost and sampler conditions A, round privacy R and modulus |
| [`poly_round_comp_gdp_composition`](spec_ledger/Paper03_CompFDP.md#L1406) | C | A + R, nonnegative μⱼ with common polynomial majorant |
| [`poly_round_comp_gdp_const_composition`](spec_ledger/Paper03_CompFDP.md#L1464) | C | A + R, nonnegative polynomially bounded μ |
| [`poly_round_comp_epsDelta_composition`](spec_ledger/Paper03_CompFDP.md#L1514) | C | A + R, polynomial ε envelope, δ ≤ 1 |
| [`boolCircuit_poly_round_comp_fdp_composition`](spec_ledger/Paper03_CompFDP.md#L1574) | C | Boolean samplers S + R and modulus |
| [`boolCircuit_poly_round_comp_gdp_composition`](spec_ledger/Paper03_CompFDP.md#L1598) | C | S + R, nonnegative μⱼ with common polynomial majorant |
| [`boolCircuit_poly_round_comp_gdp_const_composition`](spec_ledger/Paper03_CompFDP.md#L1631) | C | S + R, nonnegative polynomially bounded μ |
| [`boolCircuit_poly_round_comp_epsDelta_composition`](spec_ledger/Paper03_CompFDP.md#L1658) | C | S + R, polynomial ε envelope, δ ≤ 1 |

### 04 · [3 witnesses](spec_ledger/Paper04_VCPacking.md#L948) · [4 controls](spec_ledger/Paper04_VCPacking.md#L993)

| Printed headline | Status | Additional input for C |
|---|:---:|---|
| [`prop1_tight_peeling_bound`](spec_ledger/Paper04_VCPacking.md#L389) | C | Uniform common-law packing bound K at θγ/⌊1/((1−θ)γ)⌋ |
| [`theorem1a_main_peeling_bound`](spec_ledger/Paper04_VCPacking.md#L417) | C | Uniform common-law packing bound K at γ/(4⌈2/γ⌉) |
| [`theorem1a_vc_zero`](spec_ledger/Paper04_VCPacking.md#L441) | U | — |
| [`theorem1a_universal_packing_ub`](spec_ledger/Paper04_VCPacking.md#L457) | U | — |
| [`prop1_tight_asymptotic_ub_finite`](spec_ledger/Paper04_VCPacking.md#L476) | U | — |
| [`prop1_tight_asymptotic_ub_finite_of_lt_one`](spec_ledger/Paper04_VCPacking.md#L499) | U | — |
| [`prop1_asymptotic_const_two_finite`](spec_ledger/Paper04_VCPacking.md#L521) | U | — |
| [`theorem1a_vc_zero_measurable`](spec_ledger/Paper04_VCPacking.md#L547) | U | — |
| [`theorem1a_universal_packing_ub_measurable`](spec_ledger/Paper04_VCPacking.md#L565) | U | — |
| [`prop1_tight_asymptotic_ub_measurable`](spec_ledger/Paper04_VCPacking.md#L586) | U | — |
| [`prop1_asymptotic_const_two_measurable`](spec_ledger/Paper04_VCPacking.md#L610) | U | — |
| [`corollary1_unique_decoding_barrier_measurable`](spec_ledger/Paper04_VCPacking.md#L638) | U | — |
| [`corollary1_unique_decoding_barrier`](spec_ledger/Paper04_VCPacking.md#L666) | U | — |
| [`fixed_dataset_packing_barrier_pureDP`](spec_ledger/Paper04_VCPacking.md#L693) | U | — |
| [`fixed_dataset_packing_barrier_approxDP`](spec_ledger/Paper04_VCPacking.md#L726) | U | — |
| [`fixed_dataset_unique_decoding_postprocess_barrier`](spec_ledger/Paper04_VCPacking.md#L763) | U | — |
| [`dp_pac_packing_lower_bound_approxDP`](spec_ledger/Paper04_VCPacking.md#L815) | U | — |
| [`dp_pac_unique_decoding_postprocess_approxDP`](spec_ledger/Paper04_VCPacking.md#L844) | U | — |
| [`theorem1b_vc_one`](spec_ledger/Paper04_VCPacking.md#L898) | U | — |
| [`theorem1b_general`](spec_ledger/Paper04_VCPacking.md#L919) | U | — |

### 05 · [3 witnesses](spec_ledger/Paper05_ProperPureDP.md#L567) · [3 controls](spec_ledger/Paper05_ProperPureDP.md#L610)

| Printed headline | Status | Additional input for C |
|---|:---:|---|
| [`pureDP_dual_vc_bound`](spec_ledger/Paper05_ProperPureDP.md#L223) | U | — |
| [`pairwise_column_separation`](spec_ledger/Paper05_ProperPureDP.md#L236) | U | — |
| [`dual_vc_packing_bound`](spec_ledger/Paper05_ProperPureDP.md#L245) | U | — |
| [`dual_vc_packing_bound_class`](spec_ledger/Paper05_ProperPureDP.md#L266) | U | — |
| [`universal_double_log_floor_cover`](spec_ledger/Paper05_ProperPureDP.md#L287) | U | — |
| [`universal_double_log_floor_cover_lt_quarter`](spec_ledger/Paper05_ProperPureDP.md#L311) | U | — |
| [`universal_double_log_floor_pureDP`](spec_ledger/Paper05_ProperPureDP.md#L334) | U | — |
| [`proper_pureDP_implies_finite`](spec_ledger/Paper05_ProperPureDP.md#L359) | U | — |
| [`countable_hypothesis_impossible`](spec_ledger/Paper05_ProperPureDP.md#L369) | U | — |
| [`empErrCount_sensitivity`](spec_ledger/Paper05_ProperPureDP.md#L380) | U | — |
| [`expMechHypPMF_pureDP`](spec_ledger/Paper05_ProperPureDP.md#L390) | U | — |
| [`expMechHypPMF_bad_prob_le`](spec_ledger/Paper05_ProperPureDP.md#L401) | U | — |
| [`finite_admits_proper_pureDP`](spec_ledger/Paper05_ProperPureDP.md#L424) | U | — |
| [`infinite_class_dichotomy`](spec_ledger/Paper05_ProperPureDP.md#L439) | U | — |
| [`point_proper_pureDP_lower_bound`](spec_ledger/Paper05_ProperPureDP.md#L454) | U | — |
| [`point_improper_pureDP_upper_bound_any`](spec_ledger/Paper05_ProperPureDP.md#L467) | U | — |
| [`point_improper_pureDP_upper_bound`](spec_ledger/Paper05_ProperPureDP.md#L483) | U | — |
| [`proper_vs_improper_separation`](spec_ledger/Paper05_ProperPureDP.md#L500) | U | — |
| [`point_nat_not_properly_learnable`](spec_ledger/Paper05_ProperPureDP.md#L538) | U | — |
| [`point_nat_separation`](spec_ledger/Paper05_ProperPureDP.md#L550) | U | — |

### 08 · [7 witnesses](spec_ledger/Paper08_TurnstileCountDistinct.md#L1711) · [5 controls](spec_ledger/Paper08_TurnstileCountDistinct.md#L1879)

| Printed headline | Status | Additional input for C |
|---|:---:|---|
| [`probApproxDP_itemFull_of_itemAddRemove`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1374) | C | ProbApproxDP for per-position one-item changes |
| [`probApproxDP_eventReplace_of_eventAddRemove`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1384) | C | Event add/remove ProbApproxDP |
| [`probPureDP_eventReplace_of_eventAddRemove`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1394) | C | Event add/remove ProbPureDP |
| [`zcdp_to_approxDP_calibrated`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1404) | C | Probability laws with ZCDP at ε²/(16 log(1/δ)) |
| [`gaussianVecMech_probApproxDP`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1417) | C | Uniform ℓ₂ sensitivity and nonzero calibrated variance |
| [`approxDP_bind_good_set`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1434) | C | First-stage ApproxDP, measurable good sets with uniform failure bound, measurable probability kernels and second-stage event closeness on the first input’s good set |
| [`theorem1_twoPhase_privacy`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1456) | U | — |
| [`theorem1_twoPhase_barrier`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1470) | U | — |
| [`theorem1_twoPhase_barrier_replace`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1500) | U | — |
| [`probApproxDP_validEventReplace_of_validEventAddRemove`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1530) | C | Valid-pair add/remove ProbApproxDP |
| [`lazyATPMF_approxDP`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1542) | U | — |
| [`lazyATVector_approxDP`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1554) | U | — |
| [`coreReducedMech_probApproxDP`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1566) | C | Private core oracle at ε/3 and δ_or ≤ δ/4, positive calibrated light variance and 24T²exp(−εm/24) ≤ δ/12 |
| [`theorem2_core_equivalence`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1597) | U | — |
| [`theorem2_core_equivalence_replace`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1606) | U | — |
| [`discLapVecAddPMF_pureDP`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1615) | C | Uniform ℓ₁ sensitivity and positive rate with rate × sensitivity ≤ ε |
| [`theoremA1_checkpoint_approxDP`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1628) | U | — |
| [`theoremA1_checkpoint_pureDP`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1651) | U | — |
| [`theoremA1_checkpoint_approxDP_replace`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1669) | U | — |
| [`theoremA1_checkpoint_pureDP_replace`](spec_ledger/Paper08_TurnstileCountDistinct.md#L1692) | U | — |

### 09 · [7 witnesses](spec_ledger/Paper09_MatrixFact.md#L1012) · [4 controls](spec_ledger/Paper09_MatrixFact.md#L1149)

| Printed headline | Status | Additional input for C |
|---|:---:|---|
| [`theorem1_lower_bound`](spec_ledger/Paper09_MatrixFact.md#L511) | U | — |
| [`theorem1_upper_bound`](spec_ledger/Paper09_MatrixFact.md#L520) | U | — |
| [`theorem2_block_hankel_inf`](spec_ledger/Paper09_MatrixFact.md#L530) | U | — |
| [`theorem2_block_hankel_frob`](spec_ledger/Paper09_MatrixFact.md#L558) | U | — |
| [`theorem2_block_hankel_moreover`](spec_ledger/Paper09_MatrixFact.md#L586) | U | — |
| [`theorem2_block_hankel_minStateDim`](spec_ledger/Paper09_MatrixFact.md#L606) | U | — |
| [`theorem3_interleaved_toeplitz`](spec_ledger/Paper09_MatrixFact.md#L639) | U | — |
| [`theorem3_interleaved_unconstrained_upper`](spec_ledger/Paper09_MatrixFact.md#L663) | U | — |
| [`theorem3_full_separation`](spec_ledger/Paper09_MatrixFact.md#L681) | U | — |
| [`theorem3_corollary_r_eq_2s`](spec_ledger/Paper09_MatrixFact.md#L697) | U | — |
| [`theorem3_corollary_single_matrix`](spec_ledger/Paper09_MatrixFact.md#L710) | U | — |
| [`theorem3_interleaved_toeplitz_minStateDim`](spec_ledger/Paper09_MatrixFact.md#L726) | U | — |
| [`theorem6_part1_block_exact_and_lower`](spec_ledger/Paper09_MatrixFact.md#L756) | U | — |
| [`theorem7_mode1_vs_mode2_feasibility`](spec_ledger/Paper09_MatrixFact.md#L770) | U | — |
| [`theorem7_mimo_siso_operator_strictness`](spec_ledger/Paper09_MatrixFact.md#L784) | U | — |
| [`theorem7_partB_mode1_bias_barrier`](spec_ledger/Paper09_MatrixFact.md#L797) | U | — |
| [`theorem7_partB_mode1_bias_barrier_minStateDim`](spec_ledger/Paper09_MatrixFact.md#L812) | U | — |
| [`theorem4_monotone_lower_bound`](spec_ledger/Paper09_MatrixFact.md#L830) | U | — |
| [`theorem4_prefixSum_lower_bound`](spec_ledger/Paper09_MatrixFact.md#L847) | U | — |
| [`theorem5_asymmetric_spectral_envelope`](spec_ledger/Paper09_MatrixFact.md#L859) | C | Analytic zero-free filter, summable real series realizing it, integrable nonnegative envelope dominating the workload and two-sided filter bounds |
| [`theorem4_cm_blt_positive`](spec_ledger/Paper09_MatrixFact.md#L897) | U | — |
| [`theorem4_single_pole_blt_sharp`](spec_ledger/Paper09_MatrixFact.md#L930) | U | — |
| [`theorem4_prefixSum_blt_sharp`](spec_ledger/Paper09_MatrixFact.md#L962) | U | — |
| [`theorem9_slidingWindow_blt`](spec_ledger/Paper09_MatrixFact.md#L990) | U | — |

### 14 · [3 witnesses](spec_ledger/Paper14_LDPHierarchy.md#L1576) · [3 controls](spec_ledger/Paper14_LDPHierarchy.md#L1628)

| Printed headline | Status | Additional input for C |
|---|:---:|---|
| [`chiSqDiv_le_four_sinh_sq_of_pureDP_symm`](spec_ledger/Paper14_LDPHierarchy.md#L837) | C | PureDP of probability laws and adjacency both ways |
| [`weighted_parseval_fourier_contraction`](spec_ledger/Paper14_LDPHierarchy.md#L848) | U | — |
| [`single_user_pure_ldp_contraction`](spec_ledger/Paper14_LDPHierarchy.md#L873) | C | Full-support reference, normalized laws with density floors, κ spectral inequality, bounded measurable normalized likelihoods and positive truncated normalizer floor |
| [`single_user_approx_ldp_sinh_contraction`](spec_ledger/Paper14_LDPHierarchy.md#L923) | C | Probability reference and normalized measurable densities in [exp(−ε), exp ε] for every sample |
| [`proposition_4_1_blackboard`](spec_ledger/Paper14_LDPHierarchy.md#L956) | C | TruncatedFamily F and pure full-transcript privacy |
| [`unified_blackboard_pure_ldp_contraction`](spec_ledger/Paper14_LDPHierarchy.md#L992) | U | — |
| [`staircase_blackboard_pure_ldp_lower_bound_avg`](spec_ledger/Paper14_LDPHierarchy.md#L1028) | U | — |
| [`staircase_blackboard_pure_ldp_lower_bound`](spec_ledger/Paper14_LDPHierarchy.md#L1064) | U | — |
| [`staircase_blackboard_pure_ldp_lower_bound_public_coins`](spec_ledger/Paper14_LDPHierarchy.md#L1099) | U | — |
| [`staircase_blackboard_pure_ldp_lower_bound_public_and_est_coins`](spec_ledger/Paper14_LDPHierarchy.md#L1144) | U | — |
| [`proposition_4_1_sequential`](spec_ledger/Paper14_LDPHierarchy.md#L1201) | C | TruncatedFamily F and pure per-history channel privacy |
| [`unified_sequential_pure_ldp_contraction`](spec_ledger/Paper14_LDPHierarchy.md#L1232) | U | — |
| [`staircase_sequential_pure_ldp_lower_bound_avg`](spec_ledger/Paper14_LDPHierarchy.md#L1266) | U | — |
| [`staircase_sequential_pure_ldp_lower_bound`](spec_ledger/Paper14_LDPHierarchy.md#L1296) | U | — |
| [`staircase_sequential_pure_ldp_lower_bound_public_coins`](spec_ledger/Paper14_LDPHierarchy.md#L1325) | U | — |
| [`staircase_sequential_pure_ldp_lower_bound_public_and_est_coins`](spec_ledger/Paper14_LDPHierarchy.md#L1365) | U | — |
| [`staircase_sequential_approx_ldp_lower_bound_avg`](spec_ledger/Paper14_LDPHierarchy.md#L1416) | U | — |
| [`staircase_sequential_approx_ldp_lower_bound`](spec_ledger/Paper14_LDPHierarchy.md#L1448) | U | — |
| [`staircase_sequential_approx_ldp_lower_bound_public_coins`](spec_ledger/Paper14_LDPHierarchy.md#L1479) | U | — |
| [`staircase_sequential_approx_ldp_lower_bound_public_and_est_coins`](spec_ledger/Paper14_LDPHierarchy.md#L1521) | U | — |
