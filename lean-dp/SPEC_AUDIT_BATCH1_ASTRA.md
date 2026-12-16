# Batch 1 | Statement-only SpecAudit

**Do not certify blanket paper equivalence.** Seven modules fail the full claim check. Five pass within a narrower scope. A clean axiom report establishes no correspondence between a formal implication and an informal theorem. Even a closed example of its conclusion need not inhabit the premises of the implication.

## Evidence and decision rule

I used the [index](SPEC_LEDGER.md), the 13 specified statement ledgers and the cited target texts only. Line numbers in the discussions refer to the target texts. The declaration register below links to the printed kernel statements and classifies the displayed headlines. No proofs, Lean comments, previous audits or source implementations were used. This is a review of the supplied dump, without independent regeneration, hash verification or recompilation.

* **UNCONDITIONAL (U)** means the indicated mathematical result follows within its stated domain, including ordinary model, regularity, numerical and algorithm-class hypotheses. A lower bound can quantify over private accurate algorithms without constructing one. U for a counterexample or an algebraic identity says exactly that much.
* **CONDITIONAL ON EXPLICIT PREMISE (C)** identifies a separate mathematical input, guarantee or bridge. In particular a generic composition lemma can be valid while its concrete application remains conditional. No implication is treated as an axiom. Where there is a stronger output theorem I assess that separately.
* **FAIL (SPEC DEFECT — MUST FIX)** means a material affirmative claim would be overstated by using the displayed specification as its certificate. **PASS WITH EXPLICIT SCOPE NOTE** accepts the identified substantive result within a precisely narrower scope. **PASS (FAITHFUL & NON-VACUOUS)** requires a matching statement and meaningful non-vacuity evidence for the audited claim. Missing types remain unverified, never evidence of a false theorem or proof of its absence. Section 5 of each paper ledger is a name index. Even in expanded sections implicit parameters, proof terms (⋯) and some dependencies are suppressed. These excerpts cannot establish that every hypothesis is necessary or that the results suffice for every paper claim.

## Shared checks

[Core](spec_ledger/DPTheory_Core.md) uses Hamming distance ≤ 1 for substitution, and equality or one multiset insertion in either direction for add/remove. Reflexivity adds harmless comparisons. ApproxDP quantifies over ordered adjacent pairs and every measurable event, with factor exp ε and additive δ. PureDP omits δ. Neither alone enforces mass. ProbPureDP and ProbApproxDP add probability on every input and nonnegative budgets. **δ < 1 is still a separate check.** Zero measures satisfy bare event inequalities. PMFs, Markov kernels and explicit probability instances can independently supply mass. A generic Adj can be empty, and an indiscrete observation space can erase leaks.

ProbFDP adds probability and an antitone convex tradeoff between 0 and 1−t. The test infimum uses measurable [0,1] tests with type-I constraint, with reversed measures in FDP, harmless for symmetric adjacency. Validity alone does not force an informative curve or endpoint continuity. ProbRDP requires order > 1, ProbZCDP quantifies over all such orders, and both require probability and nonnegative budget. Renyi divergence returns infinity on failed absolute continuity or infinite integral at those orders. Order one needs a separate KL result. No generic predicate establishes causality, computability or calibration.

**Hygiene confirmed as recorded** for every row below and all four Core sections. Each transitive union is exactly {propext, Classical.choice, Quot.sound}. All report zero sorryAx, custom axiom, opaque, user unsafe, user partial, extern and user implemented_by. Compiler-only counts in unsafe/partial/implemented_by order are 0/5/0 for 02, 2/0/2 for 07, 0/1/0 each for 10 and 15, 2/1/2 for HG05 and zero otherwise. The witness/control counts in the index are labels, not coverage proofs.

## 02 · TwoPartyCDP — PASS WITH EXPLICIT SCOPE NOTE

[Target](sources/prob17_book.tex) lines 169, 296, 372, 635, 736–755. **U** for the statistical predictor, Fejér example and ideal integer channel barrier. The predictor requires positive n,s, a joint PMF, mask-respecting oracle and an actual lower bound γ on absolute averaged flip bias. Its two sides are √(1/n+1/M) and 2γ−1/√n−√(1/n+1/M). RespectsMaskKernel prevents reading hidden coordinates. The tape version uses 3s(n−1)+clog₂(s) predictor bits and a tree indexed by 3s. Its three batches overwrite coordinate i using setCoord, whose body is index-only. The bundled Fejér statement includes ProbPureDP on Hamming neighbors, respect and strict min(1/10,ε/(20√n)) advantage. The bare vector privacy lemma has a probability-strengthened companion.

The universal barrier binds the two marginals of one joint channel, ε and ε/2, agreement, average accuracy > .999 and p+q ≥ 1−η for every protocol of the displayed type. Mask PMF precedes inputs, erasure reply sees the revealed view. The floor on ℓ is a genuine restriction expressly supported by the integer variant. **No certification of the PPT OT theorem at 296**, uniform running time, bounded-bit simulation, or the unfloored continuous version follows from these types. Coin and trace definitions alone cannot prove resource bounds.

Evidence includes n=16 with wrong/right probabilities straddling 3/8 and n=4, ε=1, η=1/4, ℓ=28 with a universal application and an actual all-revealed protocol (p,q)=(0,1). The balanced four-sign adaptive subset has squared sum 4, a targeted warning about selection dependence, not a test of every oracle or computational reduction.

## 06 · Halfspaces — FAIL (SPEC DEFECT — MUST FIX)

[Target](sources/prob06_book.tex) lines 339–342 and 608 onward. **U** for exact-real adaptive privacy. The transcript and decoded output use ProbZCDP on Hamming neighbors and output ProbApproxDP without feasibility. Positive rounds and budget, Gaussian access kernels, prefix-dependent state and adaptive transcript appear explicitly. This is stronger evidence than a schedule calculation. **C** for homogeneous LP utility on each round's five transcript event complement bounds ≤ β/(10R), in addition to the nonzero constraints, inscribed ball and threshold. **C** for PAC on uniform such bounds over the supported samples and HalfspaceRelativeVCBound, itself a universal iid bad-sample probability theorem. Check the separator and grid hypotheses too. The Boolean specialization still takes a bounded wstar with lifted margin ≥1 almost surely. Ties count as errors, and abort and the zero output are failures. The failure probability is a conclusion only after these inputs. Arithmetic operation inequalities do not certify a finite-precision implementation.

The two-round privacy and feedback instances, rescaling, dimension-two separator and primal/dual examples do not jointly establish these probability inputs. Zero law, deterministic disclosure and never-halting/zero-vector failures are meaningful controls. Close the concentration and relative VC premises and instantiate the Boolean realizability bridge at the advertised sample size before calling Theorem 2 unconditional.

## 07 · StreamingPanDP — FAIL (SPEC DEFECT — MUST FIX)

[Target](sources/prob09_book.tex) lines 157, 271, 425 and 546. **U** for the DISJ reduction. **C** for the stated unconditional multipass lower bound on a positive c₀ and a universal communication lower bound c₀M/L′ for every indicated blackboard protocol solving DISJ at 1/4. The reduction alone cannot supply a uniform c₀. It uses ProbApproxDP on bounded whole-user deletion neighbors and one-per-user utility. Supply that communication theorem with uniform quantifiers.

**U** for bucket/median existence, Boyer–Moore guarantees and the master pan lower bound in the discrete-state PMF model. EventAdj includes substitution and one insertion/deletion. The pan lower bound can use substitution alone since full event privacy implies it. intrusionJoint samples the prefix state and continues from that same state on the suffix. PanPrivate tests the pair at each fixed intrusion time. The master theorem requires discrete state observations, allows arbitrary state cardinality with PMF laws and yields the strict |2^p−2| b m^p √⌊d/(2b)⌋/32 bound. This does not certify continuous-state generality or an adaptive stopping-time extension.

The first witness supplies legal parameters and both DISJ promises only. The bucket example allows error 2000 over length 100, so even constant zero would meet its accuracy clause. The majority example checks privacy/space, and D2 uses a concrete affine hash. Controls separate substitution from deletion, demonstrate overflow, reject zero mass and expose a leaking state under discrete versus indiscrete observations. Add a useful-error bucket instance and a joint pan application.

## 10 · NonSmoothSCO — FAIL (SPEC DEFECT — MUST FIX)

[Target](sources/prob12_book.tex) lines 326, 442 and 523. **U** for bounded measurable 1D subgradient transcript privacy, block-size sum, explicit zigzag and small-noise obstructions. Hamming ProbApproxDP applies also to the final phase when k≥1. **C** for optimized risk on initial, successive and terminal inequalities for arbitrary real sequences Fbar,Fw. There is no sample law or transcript in that rate conclusion. Restart and multilevel arithmetic likewise consume component estimates. Neither accounting calibrations nor min-expression inequalities yield the d-dimensional smoothed proxy algorithm or the ReSQue worst-case private algorithm of Theorems 1–2.

**Direct source counterexample.** Theorem 3 says any selection under domain-only Lipschitzness. On [0,1] the zero loss admits relative subgradient −10 at 0 and 0 at .1. With η=.1,L=1 the projected distance is .9 > .2. The compiled counterexample also supplies a global extension. Require bounded selections or global Lipschitzness with global subgradients. The pre/post-average counterexample prevents swapping the iterates. Other controls cover unnoised SGD, 2D instability and unboosted restart. The phase kernel uses projected Gaussian noise with scale 4ηⱼL√log(2/δ)/ε. Bare RDP/ZCDP conversions and independent slice composition carry probability instances. The n=8 Boolean private run, T=4/16 examples, Gaussian mixture, restart and synthetic sequence witnesses give meaningful component tests. Connect expected excess risk and actual query counts to the same algorithm.

## 11 · NonConvexSCO — PASS WITH EXPLICIT SCOPE NOTE

[Target](sources/prob13_book.tex) lines 361, 511 and 530. **U** for both output-rate theorems under the displayed smooth loss, measurability, integrability, gap and positive parameter assumptions. The throttled result uses standard Borel data. Full budget explicitly requires the derivative identity. IndividualSmoothLip has bounded gradients, Lipschitz loss and gradient and a quadratic descent inequality. Applying descent both ways with gradient Lipschitzness controls the linearization error quadratically. The two results bind Hamming ProbApproxDP and an iid integral of the population gradient norm to the same output law. Their statistical terms differ as in the target (2/5 and 1/2 powers versus √(d log(en)/n)). The public early exit can return zero. In nonrefresh steps noise scales with the iterate displacement. At zero displacement the empirical gradient difference also vanishes, leaving only the previous public value. The scalar peeled lemma alone is **C** on empirical and generalization estimates. The selector is **C** on all candidate privacy and risk guarantees.

**U** for the displayed pure ERM/SCO upper estimates, with ProbPureDP and the tighter ε′ in SCO. Restrict the combined lower-bound reading to its quantifiers. Alg takes a type, instances and data, then the conclusion chooses a loss and distribution. This alone does not handle arbitrary procedures selected after learning the public loss. The separate sampleLaw privacy lower bound places the hard family before the private solver, a useful stronger ordering for that component. The two output-rate types alone do not count gradient evaluations.

Boolean Huber data, n=100 throttling, peeled and selector examples, pure and structural examples establish concrete uses. Constant selector candidates are weak evidence by themselves. Controls test unnoised empirical gradients, the missing floor and objective perturbation support gaps. The latter needs τ below the Gaussian core probability for the nonprivacy conclusion.

## 12 · MultiEpochPABI — FAIL (SPEC DEFECT — MUST FIX)

[Target](sources/prob14_book.tex) lines 277, 375, 441, 629, 765 and 799. **C** for cyclic upper bounds on PABIChainBound or FMTT18Prop21. The former already quantifies over every admissible schedule and demands the corresponding Rényi and KL costs. The latter asserts this transfer for Gaussian projected chains with coupling and nonexpansion. This is substantial external mathematics. The schedule optimization yields the desired (E−1)/n+1/r dependence. It does not derive chain admissibility from convex SGD alone.

**C** for bounded approximate privacy on a TV-close comparison law with Rényi control or suffix PABI and contractive blocks. **C** for bounded real-order and KL results on short-chain PABI or long-chain checkpoint laws, kernels and block bounds. The abstract wrapper even takes divergence/moment alternatives. Shuffling needs permutation mixtures and final-block estimates. Probability guards and positive scales are present, but generic Adj and M do not specify actual replacement SGD. Instantiate all branches on those chains, including the α=1 KL case.

**U** for explicit linear chain obstructions and double-well TV/positive-regime results. The separate TV-to-divergence implication needs a TV lower bound. Witnesses include translated Gaussian chains with unequal starting points, a cyclic schedule, linear chain, Dobrushin, Gibbs, moment, clock and large-dimensional entropic examples. None proves the universal transfer. Controls address deterministic noise removal, unbounded growth, quadratic versus linear scaling and separation benchmarks. Clock and PL examples cannot by themselves certify all smoothness, dynamics and functional-inequality quantifiers of the final two source theorems.

## 13 · ShuffleDP — PASS WITH EXPLICIT SCOPE NOTE

[Target](sources/prob15_book.tex) lines 130, 172, 455, 507 and 540. **U** for finite public coins and finite message alphabets of arbitrary cardinality. The source permits standard Borel spaces. No limiting or discretization theorem is certified here. The public coin accompanies the histogram, private PMFs factor given it, and each user may have its own randomizer. IsShuffleDP tests the whole view via Hamming ProbApproxDP. Arbitrary probability analyzers and ENNReal risk avoid a finite-output or divergent-expectation loophole for the main lower bound.

The vector result uses δ≤1/(8n) and min(1/32,d/(512nL)). Selection kernel statements use the hard-family success or empirical success assumption. Parity uses average recovery and yields both strict inequalities. Domination and the IKOS full/dropout statements are separate, with common modulus. The explicit n=300,k=40000 witness supplies simultaneous privacy below 1/4 and failure at 1/4 after dropout. Constant and randomized response, d=1 mean, D=16 selection and d=4 parity examples include actual positive instances, though the latter successes use large ε. Identity fails below δ=1 and at δ=1 noiseless empirical recovery defeats a positive bound. Do not silently extend finite alphabets to the source's full model.

## 15 · SparsePCA — FAIL (SPEC DEFECT — MUST FIX)

[Target](sources/prob21_book.tex) lines 112, 246, 470 and 691. **C** for the detector given a uniform B/(10n) approximation to truncDetectStat. Choosing the exact statistic makes this premise satisfiable, without proving polynomial-time optimization. The margin lemma consumes null, alternate, approximation and noise bounds. InKs requires symmetry, PSD, trace one and entrywise ℓ₁ control. The body of DetectSet used by the supremum is unavailable here. The s=1 interior example gives B versus B/2, justifying the paper's separate vertex branch. Its implementation cannot be checked from the name alone.

**U** for the concrete GSPPM, pure and hybrid privacy results. Hamming adjacency, disjoint slots by injection, positive batch sizes and clips and Prob predicates matter. **C** for full-rate accuracy even after the eight sample inequalities. P_v is an arbitrary probability measure. The type requires initial diagonal concentration at β/10, per-round unit-direction concentration at β/(5(T+2)) and Gaussian norm tails at β/(10(T+2)). The middle event even contains a printed |⋯|. The conclusion correctly tests a unit output and angular error under the estimator composed with product data. Boosting also needs quantitative premises. Prove these for the spiked Gaussian family and exhibit a single legal schedule and joint parameter instance.

**C** for the statistical score route on prior risk, moment, resampling, integrability and score inequalities. Packing, testing and tournament transfers need the displayed codes, couplings, divergence or empirical comparisons. They are useful reductions. The full low-degree statements and detector accuracy are index-only. The 21 examples include s=1,2 privacy, small disjoint batches, a scalar rate budget, point/two-atom score tests, nets and finite polynomial examples. None of those examples supplies the entire Gaussian statistical application. Controls also reject unnoised detection and power iteration and show why the polynomial regime restriction matters.

## 16 · Waterfilling — PASS WITH EXPLICIT SCOPE NOTE

[Target](sources/paper1_waterfilling_book.tex) lines 200, 463, 872 and 1101–1127. **U** for the displayed conditional-CMI frontier. SpectralModel forces positive dimension, sample count, prior variances, precisions and weights. condMI compares the joint law with an independently redrawn conditional sample through KL. InAvgCondCMI uses the sum ≤ nρ. Use AdmissibleCondCMI or the explicitly guarded theorem, since the budget test alone does not ensure a Markov kernel or positive budget. The converse proves strict posterior floors, effective sizes in [0,n) and a cost inequality. The infimum theorem gives a universal lower bound and equality for the Fisher Gaussian kernel and Bayes estimator with coordinate L² guards. The cost and frontier symbols are not all expanded, so their precise formulas still need a fuller dump.

**U** for the group converse and, on the stated countability/generation domain, the Hamming ProbZCDP b²ρ hierarchy. Simultaneous all-subset equality is a separate target whose general attainability declarations appear by name only. The strict localized and two-stage estimators have all-input ProbZCDP. Their utility domains include the active-coordinate variance comparison or empty wide set / histogram sample inequalities. The rotated result quantifies over UᵀU=I and forces positive spherical variance with the harmonic bound. Retain the power-law exponent and dimension restrictions. The sparse PCA subclaims displayed establish privacy. They do not establish the target's uniform projector risk ≤1/4 or its computational conclusions.

The anisotropic two-coordinate equality witness, half allocation, active wide case, tuning, distinct peeling, rotation and power-law instances cover meaningful regimes. Zero mass, negative budget, identity, unbounded-input Fisher release, strict suboptimality and a loose classical floor distinguish information privacy from worst-case zCDP.

## 17 · SyntheticInference — FAIL (SPEC DEFECT — MUST FIX)

[Target](sources/paper3_synthetic_inference.tex) lines 372, 673–700 and 1261–1288. **U** for the concrete banded, separated clipped measurement releases under the stated budget recurrence, measurable histories and σ>0. ProbFDP uses fixed n, with MΓ/(nσ) for multiset add/remove and twice that for replacement. **C** for composition on the individual conditional guarantees. The alternating per-call tensor theorem is distinct from a single global measurement curve under arbitrary interleaving. The alternating Blackwell reduction takes a measurable simulator, two exact canonical simulation identities and a tradeoff bound for every frozen latent path. Establish these from the source conditions for a single combined firewall theorem. Splits and zero-extra-cost ensembles require the actual private subcalls and data-independent postprocessing.

**U** for the Gaussian Hotelling exact law at 1≤p<B for invertible A. This is a law in a specified Gaussian experiment. The asymptotic iff and remaining taxonomy declarations are mostly index-only. A pivot example does not prove convergence from H1–H3. **U** for the positive-μ Gaussian-location minimax lower bound with measurable mechanism, Hamming ProbFDP, probability-valued synthetic laws, finite first moments and measurable means. The ENNReal version bounds squared risk with the stated 1/(2π) factor squared. The Bochner version adds integrability. This is materially stronger than the scalar contraction reduction. The randomized mean-IPM result assumes integrability and yields exp(KL/4). For the simpler static event bound, ensure measurable weights before reading totalized integrals as expectations.

**False source implication at line 1285.** Small mean IPM does not imply small W₁. In one dimension take μ=.1 and M=1000 iid standard normal particles. Put all weight on the nearest particle to .1. On finding any particle in [.08,.12], its mean error is ≤.02. The hit probability per draw exceeds .015 since the normal density exceeds .375 there. Otherwise its error is bounded by the first particle's distance. Cauchy–Schwarz gives expected error ≤.02+√1.01·(.985)^500 < .05. Every resulting point mass has W₁ from N(.1,1) at least √(2/π), by the absolute-distance test and median optimality. Reverse the implication. A lower bound for mean-IPM accuracy still applies to W₁ accuracy. No defect in the displayed mean-IPM inequality is needed for this objection.

Examples include nonconstant pure privacy, random splits, limit-law checks, a private-mean minimax instance (d=100,n=10000), and an informative clamped risk. Controls expose zero laws, deterministic disclosure, revealing cardinality and shard sizes, constant centering, singular Gram matrices and single-table undercoverage. General pushforward transport statements require their types before certification.

## HG05 · TurnstileQuarterPower — PASS WITH EXPLICIT SCOPE NOTE

[Target](../dp-holy-grails/hg-05/astra/SOLUTION.md) §§1, 3–6. **U** for the simultaneous online existence upper bounds, including the strict corollary. Signed unit events and no-op, prefix sums through t+1 and both positive/nonzero presence conventions are explicit. Fixed streams permit integer vectors, with privacy for a single time differing on ≤2 slots and accuracy under bounded prefix counts. This covers replacement of one single-coordinate jump. Arbitrary names have full Hamming replacement and also time-preserving no-op add/remove. Privacy is on the entire output vector. IsOnline equates joint prefix laws for every equal input prefix. This is meaningful distributional causality. It does not assert executable state or memory bounds.

The bad event is existential over times inside one probability ≤β. Both privacy and accuracy attach to one existential M. The displayed rate uses 4000·depth^(3/2)·embedB·(calL+1)·log(1/δ)·T^(1/4)/ε^(3/4), also capped by T via arbErrorBound. The fixed version has 2000 and √(n/ε)+1/ε. **Scope** is an ideal discrete PMF construction with censored discrete Laplace including nulls, whereas the manuscript describes continuous noise. Internal transcript privacy is separately calibrated. combinedStepPMF orders light steps before heavy steps. Distributional online behavior is required for the decoded answers, not for that internal ordering. The existential output theorem does not identify its witness by equality to arbMech. activeUniverse, treeDepth, embedB and calL are index-only. Their intended semantics and logarithmic growth cannot be guaranteed from these types. The reconstruction lower bound is not among the expanded statements. Do not certify matching optimality from this ledger.

The Unit,T=2 example uses ε=1,δ=β=1/2. It establishes mass, privacy and a bound but does not demonstrate useful sublinear error. Embedding at −1,0,1 and projection necessity are informative. Zero law, deterministic exact counting below δ=1 and a future-dependent release fail the relevant predicates. Add a concrete below-trivial error regime and print the missing definitions.

## HG06 · NonlinearGLM — FAIL (SPEC DEFECT — MUST FIX)

[Target](../dp-holy-grails/hg-06/astra/SOLUTION.md) §§2, 4–5, 7–8. **U** for all-input wrapper privacy under LinkSpec and positive budgets. RowReplaceAdj is equality or equality outside one row, with an explicit Hamming equivalence. LinkSpec requires monotonicity, Lipschitz and window secant/cap bounds. Public checks include the additional (B+1)/√n bound. The fallback is a fixed abort. The active branch mixes abort and a Gaussian transformed by the inverse Gram square root. Internal approximation assumptions matter for generic solvers. The concrete wrapper discharges privacy independently of clean-data assumptions.

**C** for utility on GoodDesignEvent for each fixed D. It includes both Gram bounds, the window lower bound, uniform small-subset bound, maximum leverage and gradient at truth. The n chosen by requiredSampleSize passes checks and controls the radius 3a/μ+3/n²+8τ√(V/n). The end theorem bounds mechanism failure, including abort, by β/4 and proves privacy at δ/4. It does not quantify an iid dataset law or derive event probability from the stated tails. Supply a measurable joint experiment and bad-design probability ≤3β/4 (or stronger) to conclude the advertised 1−β. The sample-size function itself is index-only.

**C** for approximate preconditioning on SpikedGaussianScoreAssumptions including Stein identity, replacement centering, moments and a nonprivate sum estimate. Pure preconditioning requires RandomProjectorOverlapTail. Both use a measurable top-projector selector. At r=d>0 the pure tail premise is impossible because the only full-rank orthogonal projector is I and the claimed upper bound is strictly below one. This boundary is outside the manuscript's r≤d/2 and does not refute the intended regime. Restrict the domain and prove the prior inputs there. No displayed sample lower bound instantiates the §7 logistic experiment.

The 20-million-row logistic example proves positive gate probability >1/2 at score 20 and privacy for the inner exact solver. It does not instantiate the calibrated wrapper's statistical conclusion. Outlier equivariance and a single nonsymmetric matrix overlap are component examples. Zero law and unnoised MLE are rejected. A full-probability model witness and actual prior-score instantiation are still needed.

## Register of all 264 displayed headlines

The links use **ledger Markdown line numbers**, independent of the original Lean line labels. There are 92 witness entries and 58 control entries across these modules. These are counts of indexed tests, not 150 independent proofs of full applications. Read U as **UNCONDITIONAL within the stated domain**, C as **CONDITIONAL ON EXPLICIT PREMISE** in the third column. The third column highlights the mathematical input beyond routine domain conditions. Follow the linked statement for the complete quantifiers. C on an intermediate step may be discharged by a later U result. U on a lower bound always retains the target algorithm's privacy and performance hypotheses. No classification extends to a declaration whose statement was omitted.

### 02 · [3 witnesses](spec_ledger/Paper02_TwoPartyCDP.md#L1177) · [1 control](spec_ledger/Paper02_TwoPartyCDP.md#L1231)

| Printed headline | Status | Additional input for C |
|---|:---:|---|
| [`theorem1_randomized_threshold_predictor`](spec_ledger/Paper02_TwoPartyCDP.md#L739) | U | — |
| [`theorem1_specialization_2n`](spec_ledger/Paper02_TwoPartyCDP.md#L767) | U | — |
| [`theorem1_randomized_threshold_predictor_tape`](spec_ledger/Paper02_TwoPartyCDP.md#L802) | U | — |
| [`approxDP_prod_indep_tape`](spec_ledger/Paper02_TwoPartyCDP.md#L844) | C | ApproxDP input and independent probability tape |
| [`vecDiscLapMech_pureDP`](spec_ledger/Paper02_TwoPartyCDP.md#L856) | U | — |
| [`vecDiscLapMech_probPureDP`](spec_ledger/Paper02_TwoPartyCDP.md#L864) | U | — |
| [`theorem3A_fejer_tightness_barrier`](spec_ledger/Paper02_TwoPartyCDP.md#L872) | U | — |
| [`theorem3A_fejer_tightness_bundled`](spec_ledger/Paper02_TwoPartyCDP.md#L892) | U | — |
| [`cPrivAsym_alice_probPureDP`](spec_ledger/Paper02_TwoPartyCDP.md#L929) | U | — |
| [`cPrivAsym_bob_probPureDP`](spec_ledger/Paper02_TwoPartyCDP.md#L938) | U | — |
| [`barrier_alice_detector_bounds`](spec_ledger/Paper02_TwoPartyCDP.md#L947) | U | — |
| [`barrier_bob_chebyshev_error_le`](spec_ledger/Paper02_TwoPartyCDP.md#L966) | U | — |
| [`theorem3B_perturbed_reveal_barrier_tradeoff`](spec_ledger/Paper02_TwoPartyCDP.md#L990) | C | Both scalar attacker inequalities |
| [`barrierAliceTestStat_decomp`](spec_ledger/Paper02_TwoPartyCDP.md#L998) | U | — |
| [`barrierAliceDetector_fiber_bounds`](spec_ledger/Paper02_TwoPartyCDP.md#L1011) | U | — |
| [`protocol_alice_adv_lower_bound`](spec_ledger/Paper02_TwoPartyCDP.md#L1043) | U | — |
| [`protocol_bob_success_lower_bound`](spec_ledger/Paper02_TwoPartyCDP.md#L1057) | U | — |
| [`theorem3B_perturbed_reveal_barrier_universal`](spec_ledger/Paper02_TwoPartyCDP.md#L1072) | U | — |
| [`theorem3B_all_revealed_mask_exact`](spec_ledger/Paper02_TwoPartyCDP.md#L1115) | U | — |
| [`theorem3B_perturbed_reveal_barrier_components`](spec_ledger/Paper02_TwoPartyCDP.md#L1132) | U | — |

### 06 · [5 witnesses](spec_ledger/Paper06_Halfspaces.md#L1558) · [5 controls](spec_ledger/Paper06_Halfspaces.md#L1632)

| Printed headline | Status | Additional input for C |
|---|:---:|---|
| [`probZCDP_adaptive_compProd_gaussianVec`](spec_ledger/Paper06_Halfspaces.md#L829) | C | Private first stage and calibrated sensitivity |
| [`probZCDP_adaptive_compProd_gaussianReal`](spec_ledger/Paper06_Halfspaces.md#L845) | C | Private first stage and calibrated sensitivity |
| [`probZCDP_adaptive_pi_gaussianVec`](spec_ledger/Paper06_Halfspaces.md#L861) | C | Uniform conditional sensitivity and variance bound |
| [`probZCDP_adaptive_pi_of_density`](spec_ledger/Paper06_Halfspaces.md#L879) | C | Per-history density and Rényi moment certificates |
| [`theorem1_privacy_adaptive_probZCDP`](spec_ledger/Paper06_Halfspaces.md#L900) | C | Per-history density and Rényi moment certificates |
| [`theorem1_privacy_adaptive_probApproxDP`](spec_ledger/Paper06_Halfspaces.md#L935) | C | Per-history density and Rényi moment certificates |
| [`theorem1_alg1_schedule_probZCDP_and_probApproxDP`](spec_ledger/Paper06_Halfspaces.md#L973) | U | — |
| [`lemma3_cone_volume_growth`](spec_ledger/Paper06_Halfspaces.md#L992) | C | Trajectory, noise or perturbation bounds for the deterministic step |
| [`alg1AdaptiveAccess1_probZCDP`](spec_ledger/Paper06_Halfspaces.md#L1069) | C | Private Markov prefix |
| [`alg1AdaptiveRoundAppend_probZCDP`](spec_ledger/Paper06_Halfspaces.md#L1084) | C | Private Markov prefix |
| [`theorem1_alg1_adaptive_privacy`](spec_ledger/Paper06_Halfspaces.md#L1098) | U | — |
| [`theorem2_volume_contradiction_termination`](spec_ledger/Paper06_Halfspaces.md#L1115) | C | Initial volume and growth on every unhalted round |
| [`alg1_events_imply_lemma3_bounds`](spec_ledger/Paper06_Halfspaces.md#L1139) | C | Trajectory, noise or perturbation bounds for the deterministic step |
| [`theorem2_part1_homogeneous_lp`](spec_ledger/Paper06_Halfspaces.md#L1177) | C | All five event tails |
| [`theorem2_part1_absolute_violations`](spec_ledger/Paper06_Halfspaces.md#L1231) | C | Successful large-sample candidate |
| [`theorem2_part2_pac_halfspaces`](spec_ledger/Paper06_Halfspaces.md#L1246) | C | Quantitative separator, uniform event tails and relative VC theorem |
| [`theorem2_part2_pac_boolean_cube`](spec_ledger/Paper06_Halfspaces.md#L1327) | C | Quantitative separator, uniform event tails and relative VC theorem |
| [`theorem2_arithmetic_complexity`](spec_ledger/Paper06_Halfspaces.md#L1410) | U | — |
| [`lemma4_part1_matrix_conditioning`](spec_ledger/Paper06_Halfspaces.md#L1417) | U | — |
| [`lemma4_part3_perturbed_cone_volume_growth`](spec_ledger/Paper06_Halfspaces.md#L1452) | C | Trajectory, noise or perturbation bounds for the deterministic step |

### 07 · [4 witnesses](spec_ledger/Paper07_StreamingPanDP.md#L1218) · [4 controls](spec_ledger/Paper07_StreamingPanDP.md#L1301)

| Printed headline | Status | Additional input for C |
|---|:---:|---|
| [`thm1_param_bounds`](spec_ledger/Paper07_StreamingPanDP.md#L751) | U | — |
| [`theorem1_disj_reduction_solves`](spec_ledger/Paper07_StreamingPanDP.md#L774) | U | — |
| [`theorem1_multipass_lower_bound`](spec_ledger/Paper07_StreamingPanDP.md#L799) | C | Universal DISJ communication lower bound |
| [`pureDP_pmf_mixture`](spec_ledger/Paper07_StreamingPanDP.md#L836) | C | Seedwise PureDP with PMF outputs |
| [`bucketCappingMech_probPureDP`](spec_ledger/Paper07_StreamingPanDP.md#L847) | U | — |
| [`twoArrayMedianMech_probPureDP`](spec_ledger/Paper07_StreamingPanDP.md#L857) | U | — |
| [`thm2_case2_param_bounds`](spec_ledger/Paper07_StreamingPanDP.md#L867) | U | — |
| [`theorem2_bucketCapping_endToEnd`](spec_ledger/Paper07_StreamingPanDP.md#L897) | U | — |
| [`theorem2_binaryMedian_endToEnd`](spec_ledger/Paper07_StreamingPanDP.md#L928) | U | — |
| [`bmApproxMech_probApproxDP_eventAdj`](spec_ledger/Paper07_StreamingPanDP.md#L960) | U | — |
| [`bmApproxMech_probApproxDP`](spec_ledger/Paper07_StreamingPanDP.md#L973) | U | — |
| [`bmPureMech_probPureDP_eventAdj`](spec_ledger/Paper07_StreamingPanDP.md#L986) | U | — |
| [`bmPureMech_probPureDP`](spec_ledger/Paper07_StreamingPanDP.md#L996) | U | — |
| [`bmApproxStreamingAlg_endToEnd`](spec_ledger/Paper07_StreamingPanDP.md#L1006) | U | — |
| [`bmPureStreamingAlg_endToEnd`](spec_ledger/Paper07_StreamingPanDP.md#L1034) | U | — |
| [`theorem4_master_pan_privacy_bound`](spec_ledger/Paper07_StreamingPanDP.md#L1056) | U | — |
| [`theorem4_cor_F0`](spec_ledger/Paper07_StreamingPanDP.md#L1093) | U | — |
| [`theorem4_cor_Fp_superlinear`](spec_ledger/Paper07_StreamingPanDP.md#L1119) | U | — |
| [`theorem4_cor_lp_norm`](spec_ledger/Paper07_StreamingPanDP.md#L1146) | U | — |
| [`theoremD2_endToEnd`](spec_ledger/Paper07_StreamingPanDP.md#L1175) | U | — |

### 10 · [9 witnesses](spec_ledger/Paper10_NonSmoothSCO.md#L742) · [6 controls](spec_ledger/Paper10_NonSmoothSCO.md#L895)

| Printed headline | Status | Additional input for C |
|---|:---:|---|
| [`rdp_to_approxDP`](spec_ledger/Paper10_NonSmoothSCO.md#L222) | C | Input RDP or ZCDP with probability instances |
| [`zcdp_to_approxDP`](spec_ledger/Paper10_NonSmoothSCO.md#L232) | C | Input RDP or ZCDP with probability instances |
| [`gaussianMech_approxDP`](spec_ledger/Paper10_NonSmoothSCO.md#L243) | C | Sensitivity and variance calibration for the supplied query |
| [`lemma1_part1_calibration`](spec_ledger/Paper10_NonSmoothSCO.md#L260) | U | — |
| [`lemma1_part2_rdp_calibration`](spec_ledger/Paper10_NonSmoothSCO.md#L291) | U | — |
| [`subsampling_noise_floor_violates_approxDP_all_T`](spec_ledger/Paper10_NonSmoothSCO.md#L315) | U | — |
| [`subsampling_noise_floor_violates_approxDP`](spec_ledger/Paper10_NonSmoothSCO.md#L336) | U | — |
| [`disjoint_slices_parallel_approxDP`](spec_ledger/Paper10_NonSmoothSCO.md#L357) | C | Private disjoint components or one differing private conditional block |
| [`adaptive_disjoint_blocks_approxDP`](spec_ledger/Paper10_NonSmoothSCO.md#L374) | C | Private disjoint components or one differing private conditional block |
| [`adaptive_disjoint_slices_approxDP`](spec_ledger/Paper10_NonSmoothSCO.md#L392) | C | Private disjoint components or one differing private conditional block |
| [`phasedSGD1d_adaptive_privacy`](spec_ledger/Paper10_NonSmoothSCO.md#L414) | U | — |
| [`phasedSGD1d_optimized_risk_and_queries`](spec_ledger/Paper10_NonSmoothSCO.md#L444) | C | Initial, intermediate and terminal risk inequalities |
| [`d2_zigzag_stability_barrier`](spec_ledger/Paper10_NonSmoothSCO.md#L476) | U | — |
| [`d2_zigzag_generic_solver_barrier`](spec_ledger/Paper10_NonSmoothSCO.md#L533) | U | — |
| [`iterative_localization_telescope`](spec_ledger/Paper10_NonSmoothSCO.md#L596) | C | Initial, intermediate and terminal risk inequalities |
| [`remark1_dp_ac_sa_full_comparison`](spec_ledger/Paper10_NonSmoothSCO.md#L632) | U | — |
| [`multilevel_estimator_bounds`](spec_ledger/Paper10_NonSmoothSCO.md#L661) | C | Input error and increment estimates |
| [`boosted_restart_schedule_and_risk`](spec_ledger/Paper10_NonSmoothSCO.md#L686) | C | Restart and failure/risk inequalities |
| [`cor_small_eps_universal_linear`](spec_ledger/Paper10_NonSmoothSCO.md#L716) | U | — |
| [`cor_narrowed_open_window`](spec_ledger/Paper10_NonSmoothSCO.md#L728) | U | — |

### 11 · [5 witnesses](spec_ledger/Paper11_NonConvexSCO.md#L1631) · [5 controls](spec_ledger/Paper11_NonConvexSCO.md#L1981)

| Printed headline | Status | Additional input for C |
|---|:---:|---|
| [`theorem1_throttled_explicit_eps_delta`](spec_ledger/Paper11_NonConvexSCO.md#L801) | C | Prior population inequality |
| [`theorem1_throttled_population_rate`](spec_ledger/Paper11_NonConvexSCO.md#L830) | U | — |
| [`theorem2_peeled_full_budget`](spec_ledger/Paper11_NonConvexSCO.md#L870) | C | Empirical, generalization and moment bounds |
| [`corollary1_public_selector`](spec_ledger/Paper11_NonConvexSCO.md#L904) | C | Candidate privacy and risk guarantees |
| [`theorem2_peeled_full_budget_output`](spec_ledger/Paper11_NonConvexSCO.md#L923) | U | — |
| [`theorem3_upper_bounds_algebra`](spec_ledger/Paper11_NonConvexSCO.md#L964) | U | — |
| [`theorem3_part3_erm_packing_lower_bound`](spec_ledger/Paper11_NonConvexSCO.md#L990) | C | Disjoint packing and quantitative size/distance hypotheses |
| [`theorem3_part3_erm_small_n_lower_bound`](spec_ledger/Paper11_NonConvexSCO.md#L1032) | U | — |
| [`theorem3_part3_sco_packing_contradiction`](spec_ledger/Paper11_NonConvexSCO.md#L1048) | C | Packing cardinality and mass bound |
| [`theorem3_part3_huber_1d_separation`](spec_ledger/Paper11_NonConvexSCO.md#L1075) | U | — |
| [`theorem3_part1_erm_upper_bound`](spec_ledger/Paper11_NonConvexSCO.md#L1092) | U | — |
| [`theorem3_part2_sco_upper_bound`](spec_ledger/Paper11_NonConvexSCO.md#L1119) | U | — |
| [`theorem3_part3_erm_lower_bound_ge16`](spec_ledger/Paper11_NonConvexSCO.md#L1164) | U | — |
| [`theorem3_part3_erm_lower_bound_small_n`](spec_ledger/Paper11_NonConvexSCO.md#L1202) | U | — |
| [`theorem3_part3_sco_privacy_lower_bound`](spec_ledger/Paper11_NonConvexSCO.md#L1242) | U | — |
| [`theorem3_part3_sco_privacy_lower_bound_sampleLaw`](spec_ledger/Paper11_NonConvexSCO.md#L1278) | U | — |
| [`theorem3_part3_sco_statistical_lower_bound`](spec_ledger/Paper11_NonConvexSCO.md#L1324) | U | — |
| [`theorem3_part3_sco_combined_lower_bound`](spec_ledger/Paper11_NonConvexSCO.md#L1364) | U | — |
| [`prop1_no_needle_in_haystack`](spec_ledger/Paper11_NonConvexSCO.md#L1409) | C | Supplied regularized candidate and gradient conditions |
| [`prop1_no_needle_in_haystack_locally_lipschitz`](spec_ledger/Paper11_NonConvexSCO.md#L1430) | U | — |
| [`prop1_no_needle_in_haystack_sharp`](spec_ledger/Paper11_NonConvexSCO.md#L1457) | U | — |
| [`prop3_one_step_denoising_probZCDP`](spec_ledger/Paper11_NonConvexSCO.md#L1487) | C | Private first stage and projected gradient guarantee for utility |
| [`prop4_objpert_any_selector`](spec_ledger/Paper11_NonConvexSCO.md#L1552) | U | — |
| [`prop4_objpert_end_to_end`](spec_ledger/Paper11_NonConvexSCO.md#L1599) | U | — |

### 12 · [7 witnesses](spec_ledger/Paper12_MultiEpochPABI.md#L1685) · [5 controls](spec_ledger/Paper12_MultiEpochPABI.md#L1865)

| Printed headline | Status | Additional input for C |
|---|:---:|---|
| [`thm_unbounded_cyclic_upper`](spec_ledger/Paper12_MultiEpochPABI.md#L651) | C | Schedule-wise PABI divergence bound for the relevant pairs |
| [`thm_unbounded_cyclic_upper_of_FMTT18`](spec_ledger/Paper12_MultiEpochPABI.md#L674) | C | FMTT18Prop21 for identity projection and nonexpansive updates |
| [`thm_unbounded_cyclic_probZCDP`](spec_ledger/Paper12_MultiEpochPABI.md#L711) | C | Schedule-wise PABI divergence bound for the relevant pairs |
| [`thm_unbounded_cyclic_probZCDP_worstCase`](spec_ledger/Paper12_MultiEpochPABI.md#L731) | C | Schedule-wise PABI divergence bound for the relevant pairs |
| [`thm_unbounded_linear_lower_bound`](spec_ledger/Paper12_MultiEpochPABI.md#L753) | U | — |
| [`thm_unbounded_linear_chain_lower_bound`](spec_ledger/Paper12_MultiEpochPABI.md#L769) | U | — |
| [`thm_unbounded_linear_approxDP_lower_bound`](spec_ledger/Paper12_MultiEpochPABI.md#L789) | U | — |
| [`thm_bounded_eps_delta_pair`](spec_ledger/Paper12_MultiEpochPABI.md#L808) | C | TV comparison law with all-order Rényi bounds |
| [`thm_bounded_eps_delta_probApproxDP`](spec_ledger/Paper12_MultiEpochPABI.md#L823) | C | TV comparison law with all-order Rényi bounds |
| [`thm_bounded_eps_delta_full`](spec_ledger/Paper12_MultiEpochPABI.md#L843) | C | Suffix PABI or contracting comparison blocks and suffix estimates |
| [`thm_bounded_eps_delta_full_probApproxDP`](spec_ledger/Paper12_MultiEpochPABI.md#L891) | C | Suffix PABI or contracting comparison blocks and suffix estimates |
| [`prop_real_alpha_ge_two`](spec_ledger/Paper12_MultiEpochPABI.md#L942) | C | Direct divergence branch or intermediate moment estimates |
| [`prop_real_alpha_le_two`](spec_ledger/Paper12_MultiEpochPABI.md#L987) | C | Direct divergence branch or intermediate moment estimates |
| [`thm_bounded_rdp_probRDP`](spec_ledger/Paper12_MultiEpochPABI.md#L1034) | C | Direct divergence branch or intermediate moment estimates |
| [`thm_bounded_rdp_chain_kl`](spec_ledger/Paper12_MultiEpochPABI.md#L1118) | C | Short-chain PABI or checkpoint factorization with block controls |
| [`thm_bounded_rdp_chain`](spec_ledger/Paper12_MultiEpochPABI.md#L1201) | C | Short-chain PABI or checkpoint factorization with block controls |
| [`thm_bounded_rdp_chain_probRDP`](spec_ledger/Paper12_MultiEpochPABI.md#L1293) | C | Short-chain PABI or checkpoint factorization with block controls |
| [`cor_shuffling_kl_unrestricted`](spec_ledger/Paper12_MultiEpochPABI.md#L1383) | C | Shuffled mixtures and block/checkpoint estimates |
| [`cor_shuffling_rdp_final_block`](spec_ledger/Paper12_MultiEpochPABI.md#L1487) | C | Final-block Rényi integral bound |
| [`cor_shuffling_probRDP`](spec_ledger/Paper12_MultiEpochPABI.md#L1513) | C | Shuffled mixtures and block/checkpoint estimates |
| [`thm_double_well_chain_tv_lower_bound`](spec_ledger/Paper12_MultiEpochPABI.md#L1604) | U | — |
| [`thm_double_well_renyi_separation`](spec_ledger/Paper12_MultiEpochPABI.md#L1623) | C | Adjacent pair with TV separation |
| [`thm_double_well_chain_positive_regime`](spec_ledger/Paper12_MultiEpochPABI.md#L1641) | U | — |
| [`thm_double_well_positive_regime_exists`](spec_ledger/Paper12_MultiEpochPABI.md#L1669) | U | — |

### 13 · [9 witnesses](spec_ledger/Paper13_ShuffleDP.md#L1205) · [4 controls](spec_ledger/Paper13_ShuffleDP.md#L1321)

| Printed headline | Status | Additional input for C |
|---|:---:|---|
| [`lemma4_chi2_contraction`](spec_ledger/Paper13_ShuffleDP.md#L624) | C | Finite dominated channel hypotheses for contraction |
| [`thm_1_biased_vector_mean_mse`](spec_ledger/Paper13_ShuffleDP.md#L645) | U | — |
| [`thm_A1_sharpened_pop_mse_logGamma`](spec_ledger/Paper13_ShuffleDP.md#L666) | U | — |
| [`thm_A1_sharpened_pop_mse`](spec_ledger/Paper13_ShuffleDP.md#L687) | U | — |
| [`thm_A1_sharpened_emp_mse_logGamma`](spec_ledger/Paper13_ShuffleDP.md#L708) | U | — |
| [`thm_A1_sharpened_emp_mse`](spec_ledger/Paper13_ShuffleDP.md#L730) | U | — |
| [`cor_1_optimal_message_bound_pop`](spec_ledger/Paper13_ShuffleDP.md#L752) | U | — |
| [`cor_2_d_eq_n_separation`](spec_ledger/Paper13_ShuffleDP.md#L783) | U | — |
| [`cor_3_polylog_bit_separation`](spec_ledger/Paper13_ShuffleDP.md#L805) | U | — |
| [`thm_2_attribute_selection_dist`](spec_ledger/Paper13_ShuffleDP.md#L821) | U | — |
| [`thm_2_attribute_selection_emp`](spec_ledger/Paper13_ShuffleDP.md#L849) | U | — |
| [`cor_4_selection_separation`](spec_ledger/Paper13_ShuffleDP.md#L881) | U | — |
| [`thm_3_parity_learning`](spec_ledger/Paper13_ShuffleDP.md#L906) | U | — |
| [`thm_1_biased_vector_mean_mse_arbitrary_analyzer`](spec_ledger/Paper13_ShuffleDP.md#L934) | U | — |
| [`thm_A1_sharpened_pop_mse_arbitrary_analyzer`](spec_ledger/Paper13_ShuffleDP.md#L959) | U | — |
| [`thm_A1_sharpened_emp_mse_arbitrary_analyzer`](spec_ledger/Paper13_ShuffleDP.md#L984) | U | — |
| [`cor_1_optimal_message_bound_pop_arbitrary_analyzer`](spec_ledger/Paper13_ShuffleDP.md#L1011) | U | — |
| [`cor_1_optimal_message_bound_emp_arbitrary_analyzer`](spec_ledger/Paper13_ShuffleDP.md#L1046) | U | — |
| [`thm_2_attribute_selection_dist_kernel`](spec_ledger/Paper13_ShuffleDP.md#L1077) | U | — |
| [`thm_2_attribute_selection_emp_kernel`](spec_ledger/Paper13_ShuffleDP.md#L1103) | U | — |
| [`thm_3_parity_learning_kernel`](spec_ledger/Paper13_ShuffleDP.md#L1135) | U | — |
| [`thm_4_part1_domination_barrier`](spec_ledger/Paper13_ShuffleDP.md#L1161) | U | — |
| [`thm_4_part2_ikos_failure_on_n_div_3`](spec_ledger/Paper13_ShuffleDP.md#L1178) | U | — |
| [`thm_4_part2_ikos_privacy_on_n`](spec_ledger/Paper13_ShuffleDP.md#L1190) | U | — |

### 15 · [21 witnesses](spec_ledger/Paper15_SparsePCA.md#L1835) · [6 controls](spec_ledger/Paper15_SparsePCA.md#L2149)

| Printed headline | Status | Additional input for C |
|---|:---:|---|
| [`thm_1_truncSDP_detect_probPureDP`](spec_ledger/Paper15_SparsePCA.md#L753) | C | Uniform approximation by the supplied statistic |
| [`thm_1_detection_margin_separation`](spec_ledger/Paper15_SparsePCA.md#L771) | C | Null and alternative margins plus approximation and noise control |
| [`thm_2_gsppm_multi_batch_probApproxDP`](spec_ledger/Paper15_SparsePCA.md#L786) | C | Per-history privacy on each injected batch |
| [`cor_2_1_pure_gsppm_multi_batch_probPureDP`](spec_ledger/Paper15_SparsePCA.md#L805) | C | Per-history privacy on each injected batch |
| [`thm_2_gsppm_end_to_end_probApproxDP`](spec_ledger/Paper15_SparsePCA.md#L823) | U | — |
| [`cor_2_1_pure_gsppm_end_to_end_probPureDP`](spec_ledger/Paper15_SparsePCA.md#L840) | U | — |
| [`cor_2_2_hybrid_gsppm_end_to_end_probApproxDP`](spec_ledger/Paper15_SparsePCA.md#L851) | U | — |
| [`cor_2_2_hybrid_gsppm_randInit_probApproxDP`](spec_ledger/Paper15_SparsePCA.md#L874) | U | — |
| [`thm_2_gsppm_joint_good_event_trajectory`](spec_ledger/Paper15_SparsePCA.md#L898) | C | Stage accuracy and noise budgets, with probabilistic tails for estimator results |
| [`thm_2_gsppm_estimator_accuracy`](spec_ledger/Paper15_SparsePCA.md#L961) | C | Stage accuracy and noise budgets, with probabilistic tails for estimator results |
| [`thm_2_gsppm_full_rate_estimator_accuracy`](spec_ledger/Paper15_SparsePCA.md#L1070) | C | Stage accuracy and noise budgets, with probabilistic tails for estimator results |
| [`thm_2_boosted_gsppm_privacy_and_risk`](spec_ledger/Paper15_SparsePCA.md#L1198) | C | Stage accuracy and noise budgets, with probabilistic tails for estimator results |
| [`thm_3a_score_attack_sample_lower_bound`](spec_ledger/Paper15_SparsePCA.md#L1332) | C | Aggregate score lower and individual upper bounds |
| [`thm_3a_score_attack_estimator_lb`](spec_ledger/Paper15_SparsePCA.md#L1358) | C | Score-law, resampling, risk and moment estimates |
| [`thm_3a_score_attack_coupled_estimator_lb`](spec_ledger/Paper15_SparsePCA.md#L1409) | C | Score-law, resampling, risk and moment estimates |
| [`thm_3a_pureDP_packing_bound`](spec_ledger/Paper15_SparsePCA.md#L1572) | C | Nearby successful disjoint packing |
| [`thm_3b_pureDP_kl_hamming_bound`](spec_ledger/Paper15_SparsePCA.md#L1587) | U | — |
| [`thm_3a_truncated_coupling_approxDP_fano`](spec_ledger/Paper15_SparsePCA.md#L1598) | C | Packing and coupling inputs including distance/tail control |
| [`thm_3a_packing_fano_sample_lb`](spec_ledger/Paper15_SparsePCA.md#L1627) | C | Packing and coupling inputs including distance/tail control |
| [`thm_3b_quarterNet_detect_probPureDP`](spec_ledger/Paper15_SparsePCA.md#L1679) | U | — |
| [`thm_3b_quarterNet_detect_covered`](spec_ledger/Paper15_SparsePCA.md#L1693) | C | Cover and data-law concentration |
| [`thm_3b_binary_testing_forward_kl_lb`](spec_ledger/Paper15_SparsePCA.md#L1746) | C | Testing errors and coupling/information estimates |
| [`thm_3b_tournament_probPureDP`](spec_ledger/Paper15_SparsePCA.md#L1775) | U | — |
| [`thm_3b_tournament_separation_and_utility`](spec_ledger/Paper15_SparsePCA.md#L1793) | C | Separated candidates, nearby net point and empirical pair comparisons |

### 16 · [9 witnesses](spec_ledger/Paper16_Waterfilling.md#L1095) · [6 controls](spec_ledger/Paper16_Waterfilling.md#L1480)

| Printed headline | Status | Additional input for C |
|---|:---:|---|
| [`theorem1_distortion_vector_converse`](spec_ledger/Paper16_Waterfilling.md#L623) | U | — |
| [`theorem1_exact_infimum`](spec_ledger/Paper16_Waterfilling.md#L640) | U | — |
| [`theorem1_exact_infimum_admissible`](spec_ledger/Paper16_Waterfilling.md#L658) | U | — |
| [`theorem2_finite_group_cmi_strict_floor`](spec_ledger/Paper16_Waterfilling.md#L673) | U | — |
| [`theorem2_group_cmi_converse`](spec_ledger/Paper16_Waterfilling.md#L689) | U | — |
| [`corollary1_zcdp_group_hierarchy`](spec_ledger/Paper16_Waterfilling.md#L705) | U | — |
| [`corollary1_indirect_rd_floor`](spec_ledger/Paper16_Waterfilling.md#L728) | U | — |
| [`proposition2_n1_strict_looseness`](spec_ledger/Paper16_Waterfilling.md#L751) | U | — |
| [`theorem3_part1_probZCDP`](spec_ledger/Paper16_Waterfilling.md#L779) | U | — |
| [`theorem3_part1_alloc_probZCDP`](spec_ledger/Paper16_Waterfilling.md#L788) | U | — |
| [`theorem3_part1_alloc_risk_bound`](spec_ledger/Paper16_Waterfilling.md#L798) | U | — |
| [`theorem3_part1_risk_bound`](spec_ledger/Paper16_Waterfilling.md#L819) | U | — |
| [`theorem3_part2_probZCDP`](spec_ledger/Paper16_Waterfilling.md#L836) | U | — |
| [`theorem3_part2_risk_bound`](spec_ledger/Paper16_Waterfilling.md#L845) | U | — |
| [`theorem3_part2_noncircular_tuning`](spec_ledger/Paper16_Waterfilling.md#L872) | U | — |
| [`theorem4_harmonic_mean_collapse_rotated`](spec_ledger/Paper16_Waterfilling.md#L902) | U | — |
| [`theorem4_sparsePCA_gibbs_probZCDP`](spec_ledger/Paper16_Waterfilling.md#L920) | U | — |
| [`theorem4_sparsePCA_poly_probZCDP`](spec_ledger/Paper16_Waterfilling.md#L934) | U | — |
| [`theorem4_power_law_wf`](spec_ledger/Paper16_Waterfilling.md#L950) | U | — |
| [`theorem4_power_law_iso_upper`](spec_ledger/Paper16_Waterfilling.md#L968) | U | — |
| [`theorem4_power_law_wf_all_regimes`](spec_ledger/Paper16_Waterfilling.md#L987) | U | — |
| [`theorem4_power_law_iso_lower`](spec_ledger/Paper16_Waterfilling.md#L1009) | U | — |
| [`theorem4_power_law_iso_upper_all_regimes`](spec_ledger/Paper16_Waterfilling.md#L1038) | U | — |
| [`theorem4_power_law_iso_strict_zcdp`](spec_ledger/Paper16_Waterfilling.md#L1060) | U | — |

### 17 · [14 witnesses](spec_ledger/Paper17_SyntheticInference.md#L1832) · [11 controls](spec_ledger/Paper17_SyntheticInference.md#L2035)

| Printed headline | Status | Additional input for C |
|---|:---:|---|
| [`theorem1_part1_adaptiveGaussFilter_probFDP`](spec_ledger/Paper17_SyntheticInference.md#L633) | C | Uniform trajectory quadratic-variation bound |
| [`theorem1_part3_sampleSplit_replace_probFDP`](spec_ledger/Paper17_SyntheticInference.md#L649) | C | Private selection and conditional inference on the specified split |
| [`theorem1_part3_sampleSplit_addRemove_probFDP`](spec_ledger/Paper17_SyntheticInference.md#L667) | C | Private selection and conditional inference on the specified split |
| [`theorem1_part3_zeroEpsEnsemble_probFDP`](spec_ledger/Paper17_SyntheticInference.md#L685) | C | Private base release and probability postprocessing |
| [`lemma1_fvt_chiSq_contraction`](spec_ledger/Paper17_SyntheticInference.md#L698) | C | Score, contraction and regularity/integrability inputs |
| [`theorem3_part1_minimax_W1_lower_bound`](spec_ledger/Paper17_SyntheticInference.md#L888) | C | Coordinate risk floors and aggregate contraction |
| [`theorem3_part2_static_reweighting_barrier`](spec_ledger/Paper17_SyntheticInference.md#L908) | U | — |
| [`theorem1_part1_firewall_addRemove_probFDP`](spec_ledger/Paper17_SyntheticInference.md#L952) | U | — |
| [`theorem1_part1_firewall_replace_probFDP`](spec_ledger/Paper17_SyntheticInference.md#L995) | U | — |
| [`theorem1_part1_interleaved_blackwell_probFDP`](spec_ledger/Paper17_SyntheticInference.md#L1037) | C | Private selection and conditional Gaussian tradeoff, measurable postprocessing |
| [`theorem1_part3_fixedSplit_joint_replace_probFDP`](spec_ledger/Paper17_SyntheticInference.md#L1068) | C | Private selection and conditional inference on the specified split |
| [`theorem1_part3_randomPermSplit_replace_probFDP`](spec_ledger/Paper17_SyntheticInference.md#L1089) | C | Private selection and conditional inference on the specified split |
| [`theorem1_part3_bernoulliSplit_addRemove_probFDP`](spec_ledger/Paper17_SyntheticInference.md#L1112) | C | Private selection and conditional inference on the specified split |
| [`theorem1_part3_fixedPubSizeEnsemble_probFDP`](spec_ledger/Paper17_SyntheticInference.md#L1130) | C | Private base release and probability postprocessing |
| [`theorem2_part_a_hotelling_F_reduction`](spec_ledger/Paper17_SyntheticInference.md#L1145) | U | — |
| [`theorem3_part1_minimax_W1_end_to_end`](spec_ledger/Paper17_SyntheticInference.md#L1156) | U | — |
| [`theorem3_part2_randomized_static_reweighting_barrier`](spec_ledger/Paper17_SyntheticInference.md#L1183) | U | — |
| [`theorem1_part1_poisson_subsampled_iterated_probFDP`](spec_ledger/Paper17_SyntheticInference.md#L1203) | U | — |
| [`theorem1_part1_alternating_adaptive_probFDP`](spec_ledger/Paper17_SyntheticInference.md#L1238) | C | Every conditional selection and measurement tradeoff |
| [`theorem1_part1_alternating_blackwell_reduction`](spec_ledger/Paper17_SyntheticInference.md#L1264) | C | Common measurable simulator identities and latent-path tradeoff |
| [`theorem2_part_a_hotelling_F_exact_law`](spec_ledger/Paper17_SyntheticInference.md#L1307) | U | — |
| [`lemma1_fvt_chiSq_contraction_of_smooth_family`](spec_ledger/Paper17_SyntheticInference.md#L1333) | C | Score, contraction and regularity/integrability inputs |
| [`theorem3_part1_minimax_W1_bochner_expectation`](spec_ledger/Paper17_SyntheticInference.md#L1700) | U | — |
| [`theorem3_part2_randomized_mean_ipm_barrier`](spec_ledger/Paper17_SyntheticInference.md#L1781) | U | — |

### HG05 · [3 witnesses](spec_ledger/HG05_TurnstileQuarterPower.md#L1007) · [3 controls](spec_ledger/HG05_TurnstileQuarterPower.md#L1064)

| Printed headline | Status | Additional input for C |
|---|:---:|---|
| [`oneAtom_step_mgf_le_one`](spec_ledger/HG05_TurnstileQuarterPower.md#L544) | C | Atom likelihood ratios or marked-step hypotheses, plus charge budget for conversion |
| [`adaptivePMF_mgf_le_one`](spec_ledger/HG05_TurnstileQuarterPower.md#L564) | C | Atom likelihood ratios or marked-step hypotheses, plus charge budget for conversion |
| [`adaptivePMF_epsDeltaClose`](spec_ledger/HG05_TurnstileQuarterPower.md#L590) | C | Atom likelihood ratios or marked-step hypotheses, plus charge budget for conversion |
| [`replayStateAfter_slot_perm`](spec_ledger/HG05_TurnstileQuarterPower.md#L613) | U | — |
| [`replayStateAfter_slot_locality`](spec_ledger/HG05_TurnstileQuarterPower.md#L627) | U | — |
| [`levelDiscrepancy_eq_of_parentBlock_eq`](spec_ledger/HG05_TurnstileQuarterPower.md#L642) | U | — |
| [`abs_levelDiscrepancy_sub_le`](spec_ledger/HG05_TurnstileQuarterPower.md#L656) | U | — |
| [`learner_potential_invariant`](spec_ledger/HG05_TurnstileQuarterPower.md#L677) | C | Good-emission path and deterministic learner conditions |
| [`learner_good_noise_accuracy`](spec_ledger/HG05_TurnstileQuarterPower.md#L715) | C | Good-emission path and deterministic learner conditions |
| [`learner_marked_charge_le`](spec_ledger/HG05_TurnstileQuarterPower.md#L754) | U | — |
| [`fixedLearnerTranscript_probApproxDP`](spec_ledger/HG05_TurnstileQuarterPower.md#L773) | U | — |
| [`dyadicDecompAux_spec`](spec_ledger/HG05_TurnstileQuarterPower.md#L797) | U | — |
| [`exists_slot_perm_matching`](spec_ledger/HG05_TurnstileQuarterPower.md#L814) | U | — |
| [`fixedUniverse_main_theorem`](spec_ledger/HG05_TurnstileQuarterPower.md#L832) | U | — |
| [`fixedErrorBound_rate`](spec_ledger/HG05_TurnstileQuarterPower.md#L861) | U | — |
| [`arbTranscriptPMF_learner_support`](spec_ledger/HG05_TurnstileQuarterPower.md#L883) | U | — |
| [`arbTranscript_probApproxDP`](spec_ledger/HG05_TurnstileQuarterPower.md#L897) | U | — |
| [`arbitraryUniverse_quarterPower_theorem`](spec_ledger/HG05_TurnstileQuarterPower.md#L925) | U | — |
| [`arbErrorBound_quarterPower_rate`](spec_ledger/HG05_TurnstileQuarterPower.md#L952) | U | — |
| [`strictTurnstile_quarterPower_corollary`](spec_ledger/HG05_TurnstileQuarterPower.md#L973) | U | — |

### HG06 · [3 witnesses](spec_ledger/HG06_NonlinearGLM.md#L1070) · [2 controls](spec_ledger/HG06_NonlinearGLM.md#L1132)

| Printed headline | Status | Additional input for C |
|---|:---:|---|
| [`rowReplaceAdj_iff_hammingAdj`](spec_ledger/HG06_NonlinearGLM.md#L514) | U | — |
| [`solverStep_contraction`](spec_ledger/HG06_NonlinearGLM.md#L522) | U | — |
| [`neighbor_approx_and_certificate_sensitivity`](spec_ledger/HG06_NonlinearGLM.md#L536) | C | Approximation guarantees for supplied fit and certificate, with calibration |
| [`abs_safetyScore_sub_le_one`](spec_ledger/HG06_NonlinearGLM.md#L573) | C | Approximation guarantees for supplied fit and certificate, with calibration |
| [`gaussianRelease_epsDeltaClose`](spec_ledger/HG06_NonlinearGLM.md#L605) | C | Gaussian mean and relative Gram perturbation bounds |
| [`laplaceTailProb_pureDP`](spec_ledger/HG06_NonlinearGLM.md#L633) | U | — |
| [`glmMechanism_probApproxDP_quarter`](spec_ledger/HG06_NonlinearGLM.md#L646) | C | Approximation guarantees for supplied fit and certificate, with calibration |
| [`glmMechanism_probApproxDP`](spec_ledger/HG06_NonlinearGLM.md#L689) | C | Approximation guarantees for supplied fit and certificate, with calibration |
| [`accuracy_on_good_event`](spec_ledger/HG06_NonlinearGLM.md#L732) | C | Good design and calibrated solver/noise conditions |
| [`publicChecks_derive_side_conditions`](spec_ledger/HG06_NonlinearGLM.md#L793) | U | — |
| [`wrappedGLMMechanism_probApproxDP_quarter`](spec_ledger/HG06_NonlinearGLM.md#L822) | U | — |
| [`wrappedGLMMechanism_probApproxDP`](spec_ledger/HG06_NonlinearGLM.md#L834) | U | — |
| [`wrappedGLMMechanism_affine_equivariant`](spec_ledger/HG06_NonlinearGLM.md#L846) | U | — |
| [`simultaneous_calibration_and_accuracy`](spec_ledger/HG06_NonlinearGLM.md#L858) | U | — |
| [`explicit_sample_size_suffices`](spec_ledger/HG06_NonlinearGLM.md#L894) | U | — |
| [`wrappedGLMMechanism_end_to_end_on_good_event`](spec_ledger/HG06_NonlinearGLM.md#L922) | C | GoodDesignEvent for utility only, privacy is U |
| [`approxDP_score_bound_uncentered`](spec_ledger/HG06_NonlinearGLM.md#L958) | C | Two directional event inequalities and bounded score, centered for the second |
| [`approxDP_score_bound`](spec_ledger/HG06_NonlinearGLM.md#L976) | C | Two directional event inequalities and bounded score, centered for the second |
| [`preconditioner_approxDP_lower_bound`](spec_ledger/HG06_NonlinearGLM.md#L995) | C | SpikedGaussianScoreAssumptions and top-projector selector |
| [`preconditioner_pureDP_lower_bound`](spec_ledger/HG06_NonlinearGLM.md#L1042) | C | RandomProjectorOverlapTail and top-projector selector |

