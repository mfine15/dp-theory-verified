/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory.Defs
public import DPTheory.Composition
public import DPTheory.Mechanisms
public import DPTheory.Information

/-!
# `DPTheory`: Mathlib-Idiomatic Lean 4 Differential Privacy Library

Root import file exporting the full `DPTheory` stack:

* `DPTheory.Defs` — Adjacency (`HammingDist`, `HammingAdj` / `SubstAdj`, `AddRemoveAdj`,
  `AdjChain`), pairwise `EpsDeltaClose`, measure-theoretic `ApproxDP` / `PureDP` and
  probability-guarded `ProbPureDP` / `ProbApproxDP` / `ProbFDP` / `ProbRDP` / `ProbZCDP`,
  layer-cake expectation lifting, discrete `PMF` characterization, Neyman–Pearson `tradeoffFn` /
  `IsValidTradeoff` / `FDP` (convexity, mixture bounds, Markov-kernel data processing, and exact
  `(ε, δ)`-DP equivalence), and unified measure-theoretic & `PMF` `renyiDiv` / `RDP` (enforcing
  `1 < r`) / `ZCDP`.
* `DPTheory.Composition` — Monotonicity, deterministic & randomized post-processing
  (`Measure.map`, `Measure.bind`, `PMF.map`, `PMF.bind`, and Markov-kernel `FDP.postprocess_bind`),
  group privacy (`AdjChain` & `HammingDist`), independent & adaptive 2-step and `k`-round
  sequential composition (`Measure.prod`, `Measure.pi`, `Measure.compProd`, `Measure.bind`,
  `adaptivePi`, and joint/marginal `PMF`), and 2-block / general `m`-block parallel composition
  (`Measure.prod` and `Measure.pi`) for both `PureDP` and `ApproxDP`.
* `DPTheory.Mechanisms` — Negative sanity theorems (`deterministic_not_pureDP`,
  `deterministic_not_approxDP`, `deterministic_not_rdp`, `deterministic_not_zcdp`,
  `bool_id_not_rdp`), Binary & `k`-ary Randomized Response (with tightness, unbiased estimators,
  and exact variances), Finite Exponential & Data-Dependent Weighted Mechanisms (`expMechPMF`,
  `expMechMonotonePMF`, `weightedPMF`, McSherry–Talwar utility tail, and `weightedPMF_approxDP`),
  Discrete Laplace on `ℤ` (privacy, symmetry, exact tail & exponential upper bound, zero mean,
  exact variance), and Continuous Gaussian Mechanism (exact Rényi divergence, `ρ`-zCDP, and
  necessity / tightness via `ProbabilityTheory.gaussianReal`).
* `DPTheory.Information` — Pure-DP & Approximate-DP packing and single-event averaged lower-bound
  lemmas, measure-theoretic `tvProb` (data processing, product/pi subadditivity), KL product/pi
  tensorization, measure-theoretic `chiSqDiv` (`KL ≤ χ²`), Pinsker's inequality, deterministic &
  randomized Le Cam's two-point lemma, exposed Radon–Nikodym bounds and sharp symmetric Pure-DP →
  `χ²` / KL bounds, and sound `ℝ≥0∞`-valued `PMF` divergences (`klDivPMF`, `chiSqPMF`, `tvPMF`)
  bridged to Mathlib alongside support-dominated real-sum inequalities.
-/
