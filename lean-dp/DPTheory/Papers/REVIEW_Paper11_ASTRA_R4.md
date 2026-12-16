# Paper 11 · Round-4 sign-off

**MINOR REVISION — documentation only.** No proof regression found.

**Proposition 4 remains open.** The [concrete selector heading](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper11_NonConvexSCO.lean:15673) still claims “100% UNCONDITIONAL END-TO-END FAILURE”. The [statement](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper11_NonConvexSCO.lean:15690) gives the event bounds for every admissible τ. Privacy failure requires τ < p_core, with δ < p_core − τ for approximate DP. At τ ≥ p_core the lower bound is nonpositive. Use “Unconditional event bounds and conditional privacy failure for the concrete Gaussian mechanism”, consistent with the [universal selector](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper11_NonConvexSCO.lean:15434).

**[Witness 3](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper11_NonConvexSCO.lean:16153) closes P1-7.** The exported statement retains ERM privacy and universal utility, both SCO budgets, adjacent KL and utility, ERM adjacency and family gaps, SCO family normalization and gaps, the quantitative coin bound with positivity, and both combined bounds on one admissible instance. Both ERM branches share the same smoothness certificate. For precision, replace “every Theorem 3 theorem” with “the Theorem 3 results listed below”. The witness uses the sample-law result and does not separately specialize the [mask theorem](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper11_NonConvexSCO.lean:12269).

**[Scope summary](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper11_NonConvexSCO.lean:39) passes.** Appendix A.2 excludes the Huber trajectory limit. Corollary 1 assumes supplied mechanisms and risk bounds. Corollary 2 compares finite expressions with logs removed. Theorem 3(3) specifies sample-type-indexed algorithm families. The summary correctly qualifies Proposition 4.

**Verification.** The requested `lake env lean` run exited 0 with 0 errors and 0 warnings. The gate passed all 819 declarations with zero exemptions. Compared with the SHA-256-verified Round-3 snapshot, changes outside Witness 3 were confined to comments. No leanchecker run.

Audited SHA-256 `3aef5121ceadde59e1e50e4ff607e15cd52209d48eb4a904135b932c88f74ee7`.
