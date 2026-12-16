# Differential Privacy Theory: Manuscripts & Lean 4 Library

A collection of 29 standalone research manuscripts in differential privacy theory together with a unified Lean 4.37.0 + Mathlib formalization library.

*Status note:* These manuscripts are preprints and have not yet undergone journal or conference peer review. For each paper, the table below specifies the corresponding Lean 4 module and the exact scope of what is machine-checked in Lean.

---

## Repository Structure

```text
.
├── papers/                     # 29 standalone LaTeX + PDF manuscripts (872 pages total)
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
│   ├── SPEC_LEDGER.md          # Kernel-extracted statement-only theorem & definition ledger
│   └── spec_ledger/            # Per-module kernel-extracted statement dumps
└── .github/workflows/lean.yml  # CI running `lake build` and `leanchecker`
```

---

## Papers (01–29)

Every paper directory under `papers/` is self-contained and holds only `paper.tex` and `paper.pdf`.

| # | Title | Manuscript | Lean 4 Module & Machine-Checked Scope |
|---:|---|---|---|
| **01** | Continual Turnstile Distinct Counting with $\widetilde{O}(T^{1/4}\varepsilon^{-3/4})$ Error via Nested Online Prediction | [PDF](papers/01-turnstile-count-distinct/paper.pdf) · [TeX](papers/01-turnstile-count-distinct/paper.tex) | [`HG05_TurnstileQuarterPower.lean`](lean/DPTheory/Papers/HG05_TurnstileQuarterPower.lean) — Two-sided unconditional verification: online replacement and add/remove $(\varepsilon,\delta)$-DP, $\widetilde{O}(T^{1/4}\varepsilon^{-3/4})$ upper bound, matching $\Omega(\min\{T, T^{1/4}\varepsilon^{-3/4}\})$ lower bound via Hadamard reconstruction (both adjacencies and presence conventions, even offline), paired two-sided theorem, and a $T=2^{100}$ witness (error $> 524{,}288$ required vs. online bound $< T/2$). |
| **02** | Matching $\Theta(\log^* N \cdot \log\log^* N)$ Sample Complexity for Private Interior Points, Proper Thresholds, and VC-1 Classes | [PDF](papers/02-thresholds-and-vc1/paper.pdf) · [TeX](papers/02-thresholds-and-vc1/paper.tex) | [`ThresholdsVC1.lean`](lean/DPTheory/Papers/ThresholdsVC1.lean) — Complete two-sided matching $\Theta(\log^* N \cdot \log\log^* N)$ bounds (`ip_matching`, `threshold_matching`, `vc_one_matching`) and a concrete depth-3 recursive coupling witness. |
| **03** | Uniform Weighted SoS Width via Two Matrix Gaussian Series: Semi-Random Odd $k$-XOR Refutation at the Optimal $1/\varepsilon^2$ Rate and Vadhan's Open Problem 7.9 | [PDF](papers/03-two-tropp-sos-marginals/paper.pdf) · [TeX](papers/03-two-tropp-sos-marginals/paper.tex) | [`Paper01_TwoTroppSoS.lean`](lean/DPTheory/Papers/Paper01_TwoTroppSoS.lean) — Reduction, boosting, privacy, and a $d=3$ non-trivial witness (`α=1/4 < 1/2`, zero-vector error `1`); Grothendieck, Tropp, and Borell–TIS remain explicit analytic premises, and polynomial-time runtime is outside Lean scope. |
| **04** | The $1/\pi$ Constant in High-Privacy Continual Counting: Arbitrary Mechanisms vs. Matrix Factorization | [PDF](papers/04-continual-counting-constants/paper.pdf) · [TeX](papers/04-continual-counting-constants/paper.tex) | [`ExactContinualCountingConstants.lean`](lean/DPTheory/Papers/ExactContinualCountingConstants.lean) — Sharp $1/\pi$ leading constant, uniform second-order GDP/zCDP lower bounds (plus counterexample at $L \to 1^+$), full $\mu^4\ln T = O(1)$ GDP separation, crossovers, and a $T=65{,}536$ witness. |
| **05** | Minimax Bounds for Differentially Private Convex Optimization in $\ell_p$ and Rectangular Schatten-$p$ Spaces | [PDF](papers/05-lp-schatten-convex-opt/paper.pdf) · [TeX](papers/05-lp-schatten-convex-opt/paper.tex) | [`HG08_LpSchattenSCO.lean`](lean/DPTheory/Papers/HG08_LpSchattenSCO.lean) — Multi-dimensional Prékopa–Leindler and non-commutative matrix Clarkson curvature proved from scratch; matching vector $\ell_p$ and rectangular Schatten-$p$ ERM and population-independent SCO minimax bounds (fixed $p \ge 2$, small $\delta$). |
| **06** | Condition-Number-Free Private Nonlinear GLMs Without Covariance Release | [PDF](papers/06-nonlinear-glms-no-cov/paper.pdf) · [TeX](papers/06-nonlinear-glms-no-cov/paper.tex) | [`HG06_NonlinearGLM.lean`](lean/DPTheory/Papers/HG06_NonlinearGLM.lean) — End-to-end bounded-isotropic i.i.d. `GoodDesignEvent` ($\le \beta/16$ via $\varepsilon$-net Bernstein), Stein/Haar preconditioning lower bounds (approximate and pure DP), and a concrete logistic i.i.d. witness. |
| **07** | Separations in Distributed Differential Privacy: Interactive Local Hierarchies and the Single- vs. Multi-Message Shuffle Gap | [PDF](papers/07-distributed-dp-separations/paper.pdf) · [TeX](papers/07-distributed-dp-separations/paper.tex) | [`DistributedDPSeparations.lean`](lean/DPTheory/Papers/DistributedDPSeparations.lean) — Two-sided $\Theta(\sqrt{n}/\log n)$ single- vs. multi-message shuffle separation (`shuffle_two_sided`), full $L$-round staircase LDP upper/lower hierarchy (`staircase_hierarchy`), and blackboard/regression separations. |
| **08** | Unweighted Hall Ratios, a Sharp Saturation Cutoff, and Proper–Improper Tradeoffs for Pure Private Learning | [PDF](papers/08-hall-ratio-pure-dp/paper.pdf) · [TeX](papers/08-hall-ratio-pure-dp/paper.tex) | [`HallRatioPureDP.lean`](lean/DPTheory/Papers/HallRatioPureDP.lean) — Full Hall-ratio equivalence, $\mathrm{CD}^* \le 2$ collapse vs. $\mathrm{CD}^* = 3$ explosion, `amsy_uniform_polynomial_false`, proper–improper realization, and a prime-257 witness (4,112 vs. 12,730,945). |
| **09** | Adaptive Lower Bounds for Private Online Prediction from Experts and Proper Online Classification, with Companion Analysis of Continual-Release OCO | [PDF](papers/09-online-experts-oco/paper.pdf) · [TeX](papers/09-online-experts-oco/paper.tex) | [`PrivateOnlineLearning.lean`](lean/DPTheory/Papers/PrivateOnlineLearning.lean) — Sharp adaptive experts lower bounds, $d$-dimensional OLO lower bound and matching binary-tree FTRL upper bound, dyadic attacks, and concrete witnesses. |
| **10** | Polynomial-Round Computational $f$-DP Composition with Negligible Slack via Test-Local Bathtub Simulation | [PDF](papers/10-computational-fdp/paper.pdf) · [TeX](papers/10-computational-fdp/paper.tex) | [`Paper03_CompFDP.lean`](lean/DPTheory/Papers/Paper03_CompFDP.lean) — Polynomial-round circuit composition and an IND-CPA polynomial-circuit composition witness (`witness_ind_cpa_poly_circuit_composition`). |
| **11** | Non-Convex DP-SCO Without Hessian-Lipschitzness: Lifting the High-Privacy Exponent from $1/2$ to $2/3$ via Privacy-Throttled DP-SPIDER | [PDF](papers/11-non-convex-sco/paper.pdf) · [TeX](papers/11-non-convex-sco/paper.tex) | [`Paper11_NonConvexSCO.lean`](lean/DPTheory/Papers/Paper11_NonConvexSCO.lean) — Public-loss-first minimax lower bounds (`theorem3_part3_erm/sco_minimax`) and same-run DP-SPIDER privacy, population utility, and exact executable `gradEvalCount < n³/d`. |
| **12** | Exact Private Reverse Water-Filling: Conditional-CMI Frontiers, Group-Size-$b$ Duality, and Strict zCDP Looseness | [PDF](papers/12-reverse-waterfilling/paper.pdf) · [TeX](papers/12-reverse-waterfilling/paper.tex) | [`Paper16_Waterfilling.lean`](lean/DPTheory/Papers/Paper16_Waterfilling.lean) — Simultaneous all-subset attainability, group-size-$b$ duality, strict zCDP looseness, sparse-PCA projector risk bounds, and a concrete Gaussian witness (fixed loss `2` vs. private `≤ 1/4`). |
| **13** | Causal Discrepancy, Reconstruction Trees, and a Fourth-Root Barrier in Continual Differential Privacy | [PDF](papers/13-causal-discrepancy/paper.pdf) · [TeX](papers/13-causal-discrepancy/paper.tex) | [`CausalDiscrepancy.lean`](lean/DPTheory/Papers/CausalDiscrepancy.lean) — Ellipsoid factorization equivalence, dual-causal factorization, exact $P_2$/$P_4$ gaps (1.14 certificate), all-secant fourth-root upper bound, and adaptive Gaussian & shrinking privacy. |
| **14** | Space-Bounded Streaming Matrix Factorizations for Continual Observation | [PDF](papers/14-matrix-factorization/paper.pdf) · [TeX](papers/14-matrix-factorization/paper.tex) | [`Paper09_MatrixFact.lean`](lean/DPTheory/Papers/Paper09_MatrixFact.lean) — Streaming matrix factorization error bounds, state-space lower bounds, and finite-horizon certificates. |
| **15** | Pure-DP Design-Adaptive Linear Regression, Canonical GLMs, and Spectrum-Adaptive Risk | [PDF](papers/15-pure-dp-design-regression/paper.pdf) · [TeX](papers/15-pure-dp-design-regression/paper.tex) | [`PureDPDesignAdaptiveRegression.lean`](lean/DPTheory/Papers/PureDPDesignAdaptiveRegression.lean) — Partial formalization: continuous shell privacy/measurability, Laplace gating, adaptive parallel composition, coercivity, and logistic geometric lower bounds. |
| **16** | Private Sparse PCA via Truncated Semidefinite Programming and Geometric-Support Power Iteration | [PDF](papers/16-sparse-pca/paper.pdf) · [TeX](papers/16-sparse-pca/paper.tex) | [`Paper15_SparsePCA.lean`](lean/DPTheory/Papers/Paper15_SparsePCA.lean) — Multivariate Gaussian Hermite orthonormality, integration by parts, spanning, odd cancellation, and even tensor identity proved directly against `gaussianReal 0 1` (`thm_3c_gaussian_low_degree_bound`). |
| **17** | Distribution-Shifted Public-Assisted Differential Privacy: TV Shift in Semi-Private PAC Learning and Computational Thresholds for Synthetic Data | [PDF](papers/17-public-assisted-shift/paper.pdf) · [TeX](papers/17-public-assisted-shift/paper.tex) | [`PublicAssistedShiftDP.lean`](lean/DPTheory/Papers/PublicAssistedShiftDP.lean) — General VC $d \ge 2$ shift-PAC upper/lower bounds, unified shift PAC, ratio/$\chi^2$-PMW synthetic data privacy, and a two-copy witness. |
| **18** | Profile-Dependent Bounds for User-Level Differential Privacy Under Heterogeneous Contribution Budgets | [PDF](papers/18-heterogeneous-user-dp/paper.pdf) · [TeX](papers/18-heterogeneous-user-dp/paper.tex) | [`HeterogeneousUserDP.lean`](lean/DPTheory/Papers/HeterogeneousUserDP.lean) — Multidimensional adaptive Algorithm 3 transcript privacy (including deterministic zero-anchor fallback), water-filling zCDP/MSE, and multidimensional minimax lower bounds. |
| **19** | Unconditional Space–Accuracy–Privacy Tradeoffs for User-Level Streaming and Pan-Private Data Analysis | [PDF](papers/19-streaming-pan-privacy/paper.pdf) · [TeX](papers/19-streaming-pan-privacy/paper.tex) | [`Paper07_StreamingPanDP.lean`](lean/DPTheory/Papers/Paper07_StreamingPanDP.lean) · [`Paper08_TurnstileCountDistinct.lean`](lean/DPTheory/Papers/Paper08_TurnstileCountDistinct.lean) — User-level streaming and pan-private space–accuracy–privacy lower bounds and two-phase turnstile distinct counting. |
| **20** | Asymptotic Privacy Accounting for Multi-Epoch Shuffling: Rényi and Hockey-Stick Phase Transitions for Adaptive Gaussian DP-SGD | [PDF](papers/20-multi-epoch-shuffling-sgd/paper.pdf) · [TeX](papers/20-multi-epoch-shuffling-sgd/paper.tex) | [`MultiEpochShufflingSGD.lean`](lean/DPTheory/Papers/MultiEpochShufflingSGD.lean) — Partial formalization: adaptive finite-dimensional Gaussian transcripts, fresh permutations, Hamming-adjacency RDP/approx-DP, and exact shuffled $R_2$ identities. |
| **21** | Hidden-State Privacy Amplification by Iteration: Quadratic Rates on Bounded Convex Domains and Non-Convex Separations | [PDF](papers/21-multi-epoch-pabi/paper.pdf) · [TeX](papers/21-multi-epoch-pabi/paper.tex) | [`Paper12_MultiEpochPABI.lean`](lean/DPTheory/Papers/Paper12_MultiEpochPABI.lean) — Hidden-state PABI divergence contraction, quadratic convex rates, and non-convex separation witness. |
| **22** | Bounds for Edge-Differentially Private Densest Subgraph, Bounded-Arboricity Spectral Approximation, and Maximum Matching | [PDF](papers/22-edge-dp-graphs/paper.pdf) · [TeX](papers/22-edge-dp-graphs/paper.tex) | [`EdgeDPGraphAlgorithms.lean`](lean/DPTheory/Papers/EdgeDPGraphAlgorithms.lean) — Edge-DP densest subgraph, bounded-arboricity spectral/cut bounds, matching kernel impossibility, and padded-stream continual matching lower bound (plus saturated-stream counterexample). |
| **23** | Decentralized Pairwise-Channel, Linear Gossip, and Multi-Party Computational Differential Privacy on Arbitrary Graphs | [PDF](papers/23-decentralized-gossip-cdp/paper.pdf) · [TeX](papers/23-decentralized-gossip-cdp/paper.tex) | [`DecentralizedGossipDP.lean`](lean/DPTheory/Papers/DecentralizedGossipDP.lean) — Partial formalization: submodular packing/covering sandwich, interactive transcript factorization, sharp finite Le Cam bound, and pairwise-channel minimax bounds. |
| **24** | Private Heavy-Tailed Mean Estimation with Unknown Covariance: A Finite-Iteration Scatter and Huber Procedure | [PDF](papers/24-heavy-tailed-mean-estimation/paper.pdf) · [TeX](papers/24-heavy-tailed-mean-estimation/paper.tex) | [`HeavyTailedMeanDP.lean`](lean/DPTheory/Papers/HeavyTailedMeanDP.lean) — Partial formalization: directional moments, Huber stability/curvature, scalar Huber-PTR worst-case DP ($n \le 68$), and range-free block estimator. |
| **25** | Private Stochastic Convex Optimization with Nonsmooth Losses: Subgradient Query Bounds and One-Pass Stability | [PDF](papers/25-non-smooth-dp-sco/paper.pdf) · [TeX](papers/25-non-smooth-dp-sco/paper.tex) | [`Paper10_NonSmoothSCO.lean`](lean/DPTheory/Papers/Paper10_NonSmoothSCO.lean) — Non-smooth stability, boundary subgradient analysis, and query lower bounds. |
| **26** | Sample Complexity and Linear-Time Algorithms for Private Distribution Testing: Unequal-Sample Closeness, Independence, and Approximate Pan-Private Testing | [PDF](papers/26-private-distribution-testing/paper.pdf) · [TeX](papers/26-private-distribution-testing/paper.tex) | [`PrivateDistributionTesting.lean`](lean/DPTheory/Papers/PrivateDistributionTesting.lean) — Arbitrary-alphabet `Fin k` closeness and independence testers, Paninski/checkerboard lower bounds, matching central rates, and pan-private/shuffle reductions. |
| **27** | Semi-Honest Oblivious Transfer from Private Inner Product at the Fourth-Root Error Scale | [PDF](papers/27-two-party-cdp-oblivious-transfer/paper.pdf) · [TeX](papers/27-two-party-cdp-oblivious-transfer/paper.tex) | [`TwoPartyKLBarriers.lean`](lean/DPTheory/Papers/TwoPartyKLBarriers.lean) · [`Paper02_TwoPartyCDP.lean`](lean/DPTheory/Papers/Paper02_TwoPartyCDP.lean) — Partial formalization: asymmetric DP, $25N\rho^2$ KL-contraction, forced-tree $s\ln 2$ KL budget, finite-call barriers, plus Fourier reconstruction, erasure privacy, binary decoding, chosen-input transfer, recursive OT amplification, and a concrete parameter witness (computational ensemble simulation remains outside Lean). |
| **28** | Heavy-User Consensus under Replacement Privacy | [PDF](papers/28-heavy-user-consensus/paper.pdf) · [TeX](papers/28-heavy-user-consensus/paper.tex) | [`HeavyUserConsensus.lean`](lean/DPTheory/Papers/HeavyUserConsensus.lean) — Path-product inequality, transition exponents, dimension-free two-regime lower bound, and pure consensus upper bounds. |
| **29** | Storage and Transcript Privacy in Certified Machine Unlearning | [PDF](papers/29-certified-machine-unlearning/paper.pdf) · [TeX](papers/29-certified-machine-unlearning/paper.tex) | [`AdaptiveMachineUnlearning.lean`](lean/DPTheory/Papers/AdaptiveMachineUnlearning.lean) — Partial formalization: DISA conditional state-level exactness, balanced insertion and deletion bounds, overload counterexample, and randomized encoding storage bound. |

---

## Reproducing the Lean 4 Build & Kernel Audit

The Lean library pins Lean `4.37.0` in [`lean/lean-toolchain`](lean/lean-toolchain). Every module compiles with **0 errors, 0 warnings, 0 `sorry`, and 0 custom axioms**, depending only on Lean's standard axioms `{propext, Classical.choice, Quot.sound}`:

```bash
cd lean
lake exe cache get          # Fetch prebuilt Mathlib oleans
lake build                  # Build DPTheory Core + Audit + All paper modules
lake build --no-build       # Confirm clean up-to-date build
```

For independent kernel proof replay on machines with 16 GB RAM or less, run `leanchecker` per module:

```bash
lake env leanchecker DPTheory.Defs
lake env leanchecker DPTheory.Audit
lake env leanchecker DPTheory.Papers.HG05_TurnstileQuarterPower
```

Machine-extracted statement-only theorem and transitive definition dumps are provided in [`lean/SPEC_LEDGER.md`](lean/SPEC_LEDGER.md) and [`lean/spec_ledger/`](lean/spec_ledger/).

---

## License

Apache License 2.0 — see [LICENSE](LICENSE).
