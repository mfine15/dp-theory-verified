# Paper 16 · Round 3 final sign-off · 2026-12-16

**ACCEPT.** All four parts of [Round 2](lean-dp/DPTheory/Papers/REVIEW_Paper16_ASTRA_R2.md) P2-3 are closed. No regressions found in the audited scope.

`lake env lean DPTheory/Papers/Paper16_Waterfilling.lean` exited **0** with **0 errors and 0 warnings**. The two `ring_nf` suggestions were informational. The axiom and hygiene gate passed **1,143 declarations** with zero exemptions. No leanchecker run.

1. **[Theorem 4](lean-dp/DPTheory/Papers/Paper16_Waterfilling.lean:19781)** retains the rotated converse and feasibility, both calibration ratio bounds, both water-filling rates, frontier comparisons and cap, and active isotropic CMI and risk bounds. The strict calibration proves privacy and finite-sample risk for the same active kernel. Gibbs and polynomial release checks remain intact.
2. **[Theorem 3](lean-dp/DPTheory/Papers/Paper16_Waterfilling.lean:19631)** restores the unit-model two-stage risk at the two-stage budget via `Or.inl hcard0`. The active `Or.inr` branch retains risk and now exposes privacy, one active mode and eight bins.
3. **[Endpoint dominance](lean-dp/DPTheory/Papers/Paper16_Waterfilling.lean:19538)** uses real `b = 3/2` between 1 and 2 in both statement and proof. The separate [group test](lean-dp/DPTheory/Papers/Paper16_Waterfilling.lean:19490) correctly labels the singleton.
4. **[Peeling](lean-dp/DPTheory/Papers/Paper16_Waterfilling.lean:19748)** uses arbitrary `(B_diag η : ℝ)` throughout exclusion, positive remaining mass and almost-sure injectivity. The [Section 8 summary](lean-dp/DPTheory/Papers/Paper16_Waterfilling.lean:116) matches the witnesses.

The diff against the hash-verified Round-2 copy changes only the summary and witness blocks. Universal results, six negative controls and gate are unchanged. Audited SHA-256 `c0e9340ad1dba9a537da1ed542c3a75522ddb443bdf00d562a28d6f764bffd37`.
