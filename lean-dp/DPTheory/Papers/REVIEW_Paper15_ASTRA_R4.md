# Paper 15 · Round 4 final audit

**ACCEPT.** All remaining Round-3 findings are closed under the stated conditional scope. No regressions found.

The requested `lake env lean DPTheory/Papers/Paper15_SparsePCA.lean` run exited **0** with **0 errors and 0 warnings**. The final gate passed **1,156 local declarations** with only the three allowed axioms and one compiler-generated partial companion. I did not run leanchecker.

| Finding | Evidence in Paper15_SparsePCA.lean |
|---|---|
| P1-4 | L9630–9650 proves positivity, total size and both doubling lower bounds for `gsppmFloorBatchSizes` when T ≥ 1 and n ≥ 8T. L9763–10207 fixes Bernstein, Gumbel and Gaussian thresholds and derives all five budgets from explicit size bounds. Three concentration families remain inputs. L10854–10918 proves privacy, the 3α tail and risk ≤ 10α² for boosted GSPPM using the general calibrated base theorem and repetition condition. |
| P1-5 | L203–225, 13632–13642 and 13801–13819 restrict the 2/9 bracket to hε < log M. The other branch proves the log bound directly. L14886–14888 marks `hkl_dp` mandatory. L254–267 lists the external packing, dimension conversion, small-case fallback, non-private Fano, coupling and net inputs. |
| P1-6 | L16905–16939 and 17283–17288 scope tests to the supplied graded span. L17349–17395 uses explicit `hspan` to transfer the projection identity and bounds to evaluated polynomials of total degree ≤ D. Gaussian Hermite spanning remains external. |
| P2-3 and P2-4 | L17785–17801 proves swap probability 1/2, changed initializer odds, a score value of 1/32 and both privacy comparisons. L18367–18435 includes xy and exports degree-two coverage, unit variance, nonzero shift, projection equality and SNR. L78–79 and 272–279 qualify fixed-data tails and distinguish guarded GSPPM privacy from general inherited budgets. |

**Regression check.** The recovered 17,532-line Round-3 source matched its recorded SHA-256. The diff retained prior declarations and proofs, with changes confined to documentation, new declarations and axiom reports. The audited source SHA-256 remained `fc79eabe3c68b6617657282f41c4a8879a2773c670a9b66e028dc2edad96f97f`.
