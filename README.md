# Differential Privacy Theory: Manuscripts & Lean 4 Library

A collection of 29 standalone research manuscripts in differential privacy theory together with a unified Lean 4.37.0 + Mathlib formalization library.

*Status note:* These manuscripts are preprints and have not yet undergone journal or conference peer review. Manuscripts are ordered by research impact from Tier 1 (headline open-problem resolutions) through Tier 4 (focused technical contributions). For every paper, the table below specifies the exact Lean 4 module and an honest statement-level scope disclosure of what is machine-checked in Lean vs. what remains paper-only or conditional.

---

## Repository Structure

```text
.
├── papers/                     # 29 standalone LaTeX + PDF manuscripts ordered by tier (01–29)
│   ├── 01-turnstile-count-distinct/
│   │   ├── paper.tex
│   │   └── paper.pdf
│   └── ...
├── lean/                       # Unified Lean 4.37.0 + Mathlib library
│   ├── lakefile.toml           # Default `lake build` compiles Core + Audit + All paper modules
│   ├── lean-toolchain          # Lean 4.37.0
│   ├── DPTheory/               # Core definitions (Defs, Composition, Mechanisms, Information, Audit, All)
│   │   └── Papers/             # 40 compiled Lean 4 modules (0 errors, 0 warnings, 0 sorry, 0 custom axioms)
│   ├── scripts/                # Automated kernel axiom & transitive specification-ledger extractor
│   ├── SPEC_LEDGER.md          # Kernel-extracted statement-only theorem & definition ledger (44 modules)
│   └── spec_ledger/            # Per-module kernel-extracted statement dumps
└── .github/workflows/lean.yml  # CI running `lake build` and `leanchecker`
```

---

## Tier 1 — Flagship Open-Problem Resolutions (01–06)

| # | Title | Manuscript | Lean 4 Module & Verified Scope |
|---:|---|---|---|
| **01** | Continual Turnstile Distinct Counting with $\widetilde{O}(T^{1/4}\varepsilon^{-3/4})$ Error via Nested Online Prediction | [PDF](papers/01-turnstile-count-distinct/paper.pdf) · [TeX](papers/01-turnstile-count-distinct/paper.tex) | [`HG05_TurnstileQuarterPower.lean`](lean/DPTheory/Papers/HG05_TurnstileQuarterPower.lean) — **Two-sided unconditional:** online replacement & add/remove $(\varepsilon,\delta)$-DP, $\widetilde{O}(T^{1/4}\varepsilon^{-3/4})$ upper bound, matching $\Omega(\min\{T, T^{1/4}\varepsilon^{-3/4}\})$ Hadamard lower bound (both adjacencies & presence conventions, even offline), paired two-sided theorem, and $T=2^{100}$ witness (error $> 524{,}288$ required vs. online bound $< T/2$). |
| **02** | Matching $\Theta(\log^* N \cdot \log\log^* N)$ Sample Complexity for Private Interior Points, Proper Thresholds, and VC-1 Classes | [PDF](papers/02-thresholds-and-vc1/paper.pdf) · [TeX](papers/02-thresholds-and-vc1/paper.tex) | [`ThresholdsVC1.lean`](lean/DPTheory/Papers/ThresholdsVC1.lean) — **Full unconditional match:** two-sided matching $\Theta(\log^* N \cdot \log\log^* N)$ theorems (`ip_matching`, `threshold_matching`, `vc_one_matching`) for $\delta = c/n^{1+\gamma}$ at fixed $\alpha=\beta=1/4$, plus depth-3 witness and 6 negative controls. (`1/(\alpha\varepsilon)` scaling remains paper-only.) |
| **03** | Uniform Weighted SoS Width via Two Matrix Gaussian Series: Semi-Random Odd $k$-XOR Refutation at the Optimal $1/\varepsilon^2$ Rate and Vadhan's Open Problem 7.9 | [PDF](papers/03-two-tropp-sos-marginals/paper.pdf) · [TeX](papers/03-two-tropp-sos-marginals/paper.tex) | [`Paper01_TwoTroppSoS.lean`](lean/DPTheory/Papers/Paper01_TwoTroppSoS.lean) — **Unconditional math (all 3 analytic premises discharged from scratch):** Lipschitz Gaussian concentration (Borell–TIS via midpoint Prékopa–Leindler), Tropp's rectangular Matrix Gaussian Series (via Gaussian IBP & even trace moments), and real Grothendieck's inequality (exact Krivine constant via Gaussian hyperplane rounding) are all proved in Lean; unconditional Theorem 1, Vadhan OP 7.9 sample complexity, semi-random XOR refutation, and nontrivial $d=3$ witness (`α=1/4 < 1/2`, zero-vector error `1`). Polynomial-time SDP runtime remains outside Lean scope. |
| **04** | Minimax Bounds for Differentially Private Convex Optimization in $\ell_p$ and Rectangular Schatten-$p$ Spaces | [PDF](papers/04-lp-schatten-convex-opt/paper.pdf) · [TeX](papers/04-lp-schatten-convex-opt/paper.tex) | [`HG08_LpSchattenSCO.lean`](lean/DPTheory/Papers/HG08_LpSchattenSCO.lean) — **From-scratch unconditional (40,600 lines):** multi-dimensional Prékopa–Leindler and non-commutative matrix Clarkson curvature proved from scratch; vector $\ell_p$ and rectangular Schatten-$p$ ERM and population-independent SCO minimax bounds for fixed $p \ge 2$ and small $\delta$. |
| **05** | Unweighted Hall Ratios, a Sharp Saturation Cutoff, and Proper–Improper Tradeoffs for Pure Private Learning | [PDF](papers/05-hall-ratio-pure-dp/paper.pdf) · [TeX](papers/05-hall-ratio-pure-dp/paper.tex) | [`HallRatioPureDP.lean`](lean/DPTheory/Papers/HallRatioPureDP.lean) — **Core unconditional:** two-sided `hall_equivalence`, `fixed_accuracy_equivalence`, $\mathrm{CD}^*=3$ moment-curve separation (`moment_rates`, `cd_three_separation`), $\mathrm{CD}^* \le 2$ collapse, `amsy_uniform_polynomial_false`, and prime-257 witness (4,112 vs. 12,730,945). |
| **06** | Condition-Number-Free Private Nonlinear GLMs Without Covariance Release | [PDF](papers/06-nonlinear-glms-no-cov/paper.pdf) · [TeX](papers/06-nonlinear-glms-no-cov/paper.tex) | [`HG06_NonlinearGLM.lean`](lean/DPTheory/Papers/HG06_NonlinearGLM.lean) — **Scoped:** worst-case privacy and both Stein/Haar preconditioning lower bounds (`preconditioner_approxDP_spiked`, `preconditioner_pureDP_spiked`) are unconditional; `GoodDesignEvent` is discharged unconditionally for bounded isotropic designs at $\sim d^3$ samples, while $\widetilde{O}(d/\alpha^2 + d/(\alpha\varepsilon))$ with unknown $\Sigma$ / unbounded sub-Gaussian features holds conditional on `GoodDesignEvent`. |

---

## Tier 2 — Major Theoretical Advances (07–14)

| # | Title | Manuscript | Lean 4 Module & Verified Scope |
|---:|---|---|---|
| **07** | The $1/\pi$ Constant in High-Privacy Continual Counting: Arbitrary Mechanisms vs. Matrix Factorization | [PDF](papers/07-continual-counting-constants/paper.pdf) · [TeX](papers/07-continual-counting-constants/paper.tex) | [`ExactContinualCountingConstants.lean`](lean/DPTheory/Papers/ExactContinualCountingConstants.lean) — **Core:** sharp $1/\pi$ leading lower bound for arbitrary (including biased/offline) mechanisms under zCDP/GDP (`binary_lower_all`), repaired uniform second-order lower bounds (plus counterexample at $L \to 1^+$), $\mu^4\ln T = O(1)$ GDP separation, and crossovers. (General-matrix & GREM bounds remain paper-only.) |
| **08** | Separations in Distributed Differential Privacy: Interactive Local Hierarchies and the Single- vs. Multi-Message Shuffle Gap | [PDF](papers/08-distributed-dp-separations/paper.pdf) · [TeX](papers/08-distributed-dp-separations/paper.tex) | [`DistributedDPSeparations.lean`](lean/DPTheory/Papers/DistributedDPSeparations.lean) — **Scoped:** two-sided $\Theta(\sqrt{n}/\log n)$ shuffle separation (`shuffle_two_sided`), interactive staircase lower bounds, and Gaussian recovery upper bound. (General-$k$ pure blackboard and full $\alpha \le 1/4$ decay remain paper-only.) |
| **09** | Polynomial-Round Computational $f$-DP Composition with Negligible Slack via Test-Local Bathtub Simulation | [PDF](papers/09-computational-fdp/paper.pdf) · [TeX](papers/09-computational-fdp/paper.tex) | [`Paper03_CompFDP.lean`](lean/DPTheory/Papers/Paper03_CompFDP.lean) — **Core:** polynomial-round circuit composition (`IsContinuousTradeoff` / bathtub simulation) and an IND-CPA polynomial-circuit composition witness (`witness_ind_cpa_poly_circuit_composition`). |
| **10** | Semi-Honest Oblivious Transfer from Private Inner Product at the Fourth-Root Error Scale | [PDF](papers/10-two-party-cdp-oblivious-transfer/paper.pdf) · [TeX](papers/10-two-party-cdp-oblivious-transfer/paper.tex) | [`Paper02_TwoPartyCDP.lean`](lean/DPTheory/Papers/Paper02_TwoPartyCDP.lean) · [`TwoPartyKLBarriers.lean`](lean/DPTheory/Papers/TwoPartyKLBarriers.lean) — **Scoped / Partial:** executable randomized-threshold predictor, Fejér tightness, perturbed-reveal barrier, plus Fourier reconstruction, erasure privacy, binary decoding, chosen-input transfer, recursive OT amplification, and supplementary KL barriers. (Full computational protocol ensemble & asymptotic OT simulation remain paper-only.) |
| **11** | Sample Complexity and Linear-Time Algorithms for Private Distribution Testing: Unequal-Sample Closeness, Independence, and Approximate Pan-Private Testing | [PDF](papers/11-private-distribution-testing/paper.pdf) · [TeX](papers/11-private-distribution-testing/paper.tex) | [`PrivateDistributionTesting.lean`](lean/DPTheory/Papers/PrivateDistributionTesting.lean) — **Scoped:** finite-alphabet $(\varepsilon,\delta)$ closeness/independence lower bounds, pure-DP testers, and matching $1/(\alpha\varepsilon)$ central rate when $6k\varepsilon \le \alpha$. (Sublinear $k^{2/3}/\alpha^{4/3}$ Poisson-deletion upper bound and pan-private lower bound remain paper-only.) |
| **12** | Private Sparse PCA via Truncated Semidefinite Programming and Geometric-Support Power Iteration | [PDF](papers/12-sparse-pca/paper.pdf) · [TeX](papers/12-sparse-pca/paper.tex) | [`Paper15_SparsePCA.lean`](lean/DPTheory/Papers/Paper15_SparsePCA.lean) — **Scoped (GSPPM & Hermite unconditional):** privacy of all estimator variants, quarter-net, tournament, Gaussian Hermite low-degree projection (`gaussianReal 0 1`), and full-rate spiked-Gaussian GSPPM accuracy (all 3 concentration premises discharged under $N(0, I + \theta v v^\top)$ with joint privacy/accuracy witness, `1,333` decls, `leanchecker` exit `0`) are unconditional; SDP, score-attack, and packing premises remain conditional. |
| **13** | Adaptive Lower Bounds for Private Online Prediction from Experts and Proper Online Classification, with Companion Analysis of Continual-Release OCO | [PDF](papers/13-online-experts-oco/paper.pdf) · [TeX](papers/13-online-experts-oco/paper.tex) | [`PrivateOnlineLearning.lean`](lean/DPTheory/Papers/PrivateOnlineLearning.lean) — **Scoped:** adaptive experts lower bound for $d \ge (64T)^2$ and $\delta \le \varepsilon/(4\sqrt{T})$, oblivious $d$-dimensional padded FTRL upper bound, and prior-average OLO lower bound. (User-level, stochastic classification, and blocked noisy Hedge remain paper-only.) |
| **14** | Space-Bounded Streaming Matrix Factorizations for Continual Observation | [PDF](papers/14-matrix-factorization/paper.pdf) · [TeX](papers/14-matrix-factorization/paper.tex) | [`Paper09_MatrixFact.lean`](lean/DPTheory/Papers/Paper09_MatrixFact.lean) — **Core:** streaming matrix factorization bounds (prefix-sum factor $\le 11 H_a$), state-space lower bounds, and finite-horizon error certificates. |

---

## Tier 3 — Strong Specialist Contributions (15–22)

| # | Title | Manuscript | Lean 4 Module & Verified Scope |
|---:|---|---|---|
| **15** | Bounds for Edge-Differentially Private Densest Subgraph, Bounded-Arboricity Spectral Approximation, and Maximum Matching | [PDF](papers/15-edge-dp-graphs/paper.pdf) · [TeX](papers/15-edge-dp-graphs/paper.tex) | [`EdgeDPGraphAlgorithms.lean`](lean/DPTheory/Papers/EdgeDPGraphAlgorithms.lean) — **Scoped:** matching densest-subgraph lower/upper bounds, matching-kernel impossibility, planted spectral/cut lower bounds, and padded-stream logarithmic packing lower bound (plus saturated-stream counterexample). (Polynomial $n^{1/4}$/$T^{1/4}$ continual matching bounds and Gaussian $(\varepsilon,\delta)$ variants remain paper-only.) |
| **16** | Distribution-Shifted Public-Assisted Differential Privacy: TV Shift in Semi-Private PAC Learning and Computational Thresholds for Synthetic Data | [PDF](papers/16-public-assisted-shift/paper.pdf) · [TeX](papers/16-public-assisted-shift/paper.tex) | [`PublicAssistedShiftDP.lean`](lean/DPTheory/Papers/PublicAssistedShiftDP.lean) — **Scoped:** general VC $d \ge 2$ shift lower bound, unified shift PAC on ordered-cut finite domains, and ratio/$\chi^2$-PMW privacy and accuracy. ($\log^*(d_L)$ approximate-DP range and OWF cryptographic hardness remain paper-only.) |
| **17** | Pure-DP Design-Adaptive Linear Regression, Canonical GLMs, and Spectrum-Adaptive Risk | [PDF](papers/17-pure-dp-design-regression/paper.pdf) · [TeX](papers/17-pure-dp-design-regression/paper.tex) | [`PureDPDesignAdaptiveRegression.lean`](lean/DPTheory/Papers/PureDPDesignAdaptiveRegression.lean) — **Scoped:** pure-DP privacy of shell/two-stage/gated/spectral algorithms, condition-number/exponential risk lower bounds, plus end-to-end pure-DP population regression upper bound for finite-support bounded isotropic designs with bounded noise in arbitrary dimension and a concrete witness (population risk $\le 1/4$ vs. zero predictor's $1$; `300` decls, `leanchecker` exit `0`). General-covariance/unbounded sub-Gaussian designs, spectrum-adaptive risk, and approximate-DP GLMs remain paper-only. |
| **18** | Hidden-State Privacy Amplification by Iteration: Quadratic Rates on Bounded Convex Domains and Non-Convex Separations | [PDF](papers/18-multi-epoch-pabi/paper.pdf) · [TeX](papers/18-multi-epoch-pabi/paper.tex) | [`Paper12_MultiEpochPABI.lean`](lean/DPTheory/Papers/Paper12_MultiEpochPABI.lean) — **Unconditional PABI (`FMTT18Prop21` discharged):** proved `FMTT18Prop21_unconditional` via clipped Gaussian drift coupling + adaptive Rényi composition, with 15 unconditional cyclic, bounded-domain, and shuffled PABI upper-bound theorems plus unconditional non-convex separation witness (`1,633` declarations, `leanchecker` exit `0`). |
| **19** | Asymptotic Privacy Accounting for Multi-Epoch Shuffling: Rényi and Hockey-Stick Phase Transitions for Adaptive Gaussian DP-SGD | [PDF](papers/19-multi-epoch-shuffling-sgd/paper.pdf) · [TeX](papers/19-multi-epoch-shuffling-sgd/paper.tex) | [`MultiEpochShufflingSGD.lean`](lean/DPTheory/Papers/MultiEpochShufflingSGD.lean) — **Scoped / Partial:** exact non-adaptive shuffled $R_2$ phase transition and epoch threshold, plus baseline adaptive RDP/DP composition. (Adaptive $1/n$ amplification, general Rényi orders, and hockey-stick formula remain paper-only.) |
| **20** | Private Heavy-Tailed Mean Estimation with Unknown Covariance: A Finite-Iteration Scatter and Huber Procedure | [PDF](papers/20-heavy-tailed-mean-estimation/paper.pdf) · [TeX](papers/20-heavy-tailed-mean-estimation/paper.tex) | [`HeavyTailedMeanDP.lean`](lean/DPTheory/Papers/HeavyTailedMeanDP.lean) — **Scoped:** all-$n$ worst-case $(\varepsilon,\delta)$-DP for finite-iteration scalar `huberPTR_all_n` (1-Lipschitz margin + certified neighbor stability), finite-variance 1D accuracy $400\sigma/\sqrt{n}$ with joint release/accuracy probability $\ge 49/64$, concrete non-degenerate witness ($n=4\times 10^6, \varepsilon=1, \delta=10^{-6}$, error $\le 1/5$, prob $> 3/4$), plus scatter/pure-DP impossibility (`201` decls, `leanchecker` exit `0`). Multivariate unknown-covariance scatter/Huber solver remains paper-only. |
| **21** | Causal Discrepancy, Reconstruction Trees, and a Fourth-Root Barrier in Continual Differential Privacy | [PDF](papers/21-causal-discrepancy/paper.pdf) · [TeX](papers/21-causal-discrepancy/paper.tex) | [`CausalDiscrepancy.lean`](lean/DPTheory/Papers/CausalDiscrepancy.lean) — **Scoped:** common-covariance inequality, exact $P_2$/$P_4$ gaps (1.14 certificate), affine/time barriers, $T^{1/4}$ turnstile lower bound, and shrinking-privacy upper bound. (General-workload shrinking converse and asymptotic Hadamard separation remain paper-only.) |
| **22** | Profile-Dependent Bounds for User-Level Differential Privacy Under Heterogeneous Contribution Budgets | [PDF](papers/22-heterogeneous-user-dp/paper.pdf) · [TeX](papers/22-heterogeneous-user-dp/paper.tex) | [`HeterogeneousUserDP.lean`](lean/DPTheory/Papers/HeterogeneousUserDP.lean) — **Scoped:** exact water-filling duality, end-to-end `algorithmThreeDP` privacy with discharged sensitivities, and $d=1$-tight lower bounds. (Multidimensional $\sqrt{d}$ privacy scaling, Algorithm 3 utility, and unknown-profile separation remain paper-only.) |

---

## Tier 4 — Focused Technical Contributions (23–29)

| # | Title | Manuscript | Lean 4 Module & Verified Scope |
|---:|---|---|---|
| **23** | Non-Convex DP-SCO Without Hessian-Lipschitzness: Lifting the High-Privacy Exponent from $1/2$ to $2/3$ via Privacy-Throttled DP-SPIDER | [PDF](papers/23-non-convex-sco/paper.pdf) · [TeX](papers/23-non-convex-sco/paper.tex) | [`Paper11_NonConvexSCO.lean`](lean/DPTheory/Papers/Paper11_NonConvexSCO.lean) — **Full unconditional:** public-loss-first ERM & SCO minimax lower bounds (`theorem3_part3_erm/sco_minimax`) and same-run DP-SPIDER privacy, population rate, and exact executable `gradEvalCount * d < n³`. |
| **24** | Exact Private Reverse Water-Filling: Conditional-CMI Frontiers, Group-Size-$b$ Duality, and Strict zCDP Looseness | [PDF](papers/24-reverse-waterfilling/paper.pdf) · [TeX](papers/24-reverse-waterfilling/paper.tex) | [`Paper16_Waterfilling.lean`](lean/DPTheory/Papers/Paper16_Waterfilling.lean) — **Scoped:** complete Theorem 1 converse/attainment, simultaneous all-subset attainability, Corollary 1 hierarchy, and strict zCDP clipping mechanisms; sparse-PCA projector risk proves attainability at $m \sim d^k$ rather than $\widetilde{O}(k^2/\lambda^2)$, and SDH hardness is paper-only. |
| **25** | Unconditional Space–Accuracy–Privacy Tradeoffs for User-Level Streaming and Pan-Private Data Analysis | [PDF](papers/25-streaming-pan-privacy/paper.pdf) · [TeX](papers/25-streaming-pan-privacy/paper.tex) | [`Paper07_StreamingPanDP.lean`](lean/DPTheory/Papers/Paper07_StreamingPanDP.lean) · [`Paper08_TurnstileCountDistinct.lean`](lean/DPTheory/Papers/Paper08_TurnstileCountDistinct.lean) — **Scoped / Conditional:** two-phase count-distinct privacy/utility and streaming/pan-private space lower bounds (with Gronemeier–Jayram communication bound as a named premise). |
| **26** | Private Stochastic Convex Optimization with Nonsmooth Losses: Subgradient Query Bounds and One-Pass Stability | [PDF](papers/26-non-smooth-dp-sco/paper.pdf) · [TeX](papers/26-non-smooth-dp-sco/paper.tex) | [`Paper10_NonSmoothSCO.lean`](lean/DPTheory/Papers/Paper10_NonSmoothSCO.lean) — **Scoped:** end-to-end 1D `phasedSGD1dTranscript` privacy + i.i.d. expected excess population risk $\frac{4RL}{\sqrt{n}} + \frac{136RL\sqrt{\log(2/\delta)}}{\varepsilon n}$ with concrete two-population witness (`764` decls, `leanchecker` exit `0` in `22.5s`), plus unconditional 2D zigzag barrier and noise-floor violation. Multidimensional Theorems 1–2 (minibatch & ReSQue) remain paper-only. |
| **27** | Decentralized Pairwise-Channel, Linear Gossip, and Multi-Party Computational Differential Privacy on Arbitrary Graphs | [PDF](papers/27-decentralized-gossip-cdp/paper.pdf) · [TeX](papers/27-decentralized-gossip-cdp/paper.tex) | [`DecentralizedGossipDP.lean`](lean/DPTheory/Papers/DecentralizedGossipDP.lean) — **Scoped:** interactive `PairwiseChannelDP` over arbitrary finite graphs, general-graph summation lower bound `pairwise_channel_sum_lower` (explicit constant $1/64000$), concrete separation witness `witness_pairwise_channel_lower` (decentralized error $> 3$ vs. central error $\le 2$), plus packing/covering sandwich, interactive factorization, and sharp finite Le Cam (`411` decls, `leanchecker` exit `0`). Cryptographic trichotomy remains paper-only. |
| **28** | Heavy-User Consensus under Replacement Privacy | [PDF](papers/28-heavy-user-consensus/paper.pdf) · [TeX](papers/28-heavy-user-consensus/paper.tex) | [`HeavyUserConsensus.lean`](lean/DPTheory/Papers/HeavyUserConsensus.lean) — **Scoped:** complete two-regime lower bound (`minimax_lower`) and exact recovery; matching upper bound in Lean covers dimension-limited ranges with coarser constants ($e^{33}$ vs. paper's $26$), while the two-tier limiting floor remains paper-only. |
| **29** | Storage and Transcript Privacy in Certified Machine Unlearning | [PDF](papers/29-certified-machine-unlearning/paper.pdf) · [TeX](papers/29-certified-machine-unlearning/paper.tex) | [`AdaptiveMachineUnlearning.lean`](lean/DPTheory/Papers/AdaptiveMachineUnlearning.lean) — **Scoped:** end-to-end smooth convex unlearning storage lower bound $B \ge e^{-\varepsilon}dT/40 \ge e^{-\varepsilon}d/(256000\alpha)$ derived directly from an explicit smooth convex loss, i.i.d. distribution, deletion-list bridge, and bounded-deletion tail, with concrete witness (`n=1600, m=400, d=80` proving $\ge 2$ bits), plus joint-privacy TV penalty, exact sharded retraining, and noisy tree (`425` decls, `leanchecker` exit `0`). Multidimensional $\sqrt{m}$ transcript separation remains paper-only. |

---

## Reproducing the Lean 4 Build & Kernel Replay

The Lean library pins Lean `4.37.0` in [`lean/lean-toolchain`](lean/lean-toolchain). All **47 project modules** (Core + Audit + All + 40 paper modules) compile with **0 errors, 0 warnings, 0 `sorry`, and 0 custom axioms**, and all **47/47** pass independent `leanchecker` kernel replay with transitive axiom union `{Classical.choice, Quot.sound, propext}`:

```bash
cd lean
lake exe cache get          # Fetch prebuilt Mathlib oleans
lake build                  # Build DPTheory Core + Audit + All paper modules
lake build --no-build       # Confirm clean up-to-date build
```

For independent kernel proof replay on machines with 16 GB RAM or less, run `leanchecker` per module:

```bash
LEAN_NUM_THREADS=1 lake env leanchecker DPTheory.Defs
LEAN_NUM_THREADS=1 lake env leanchecker DPTheory.Audit
LEAN_NUM_THREADS=1 lake env leanchecker DPTheory.Papers.HG05_TurnstileQuarterPower
```

Machine-extracted statement-only theorem and transitive definition dumps across 44 audited modules (361,709 lines, 30,768 kernel declarations, 8,867 full public theorem types, 0 index-only theorems, 267 compiled witnesses, 168 negative controls) are provided in [`lean/SPEC_LEDGER.md`](lean/SPEC_LEDGER.md) and [`lean/spec_ledger/`](lean/spec_ledger/).

---

## License

Apache License 2.0 — see [LICENSE](LICENSE).
