# Paper 10 · Round-3 final sign-off

**ACCEPT** for the stated component theorems. All six items are closed. No regression found in the audited module.

The requested `lake env lean DPTheory/Papers/Paper10_NonSmoothSCO.lean` run exited **0** with **0 errors and 0 warnings**. The automated axiom gate passed **592 declarations**. I did not run leanchecker.

| Item | Verification in Paper10_NonSmoothSCO.lean |
|---|---|
| R2.1 | Lines 101–145, 2890–2892, 3155–3158 and 3343–3375 separate scheduled slice sizes from executed calls and conditional scalar risk from transcript utility. The missing schedule, sampling, moment and expected-loss links are explicit. |
| R2.2 | Lines 3195–3198 agree with 3358–3375 on η = (R/L)/(√n + c_priv) and √n ≤ 4^(k−1). |
| R2.3 | Lines 5450–5580 bound A by both branches of K. Combining A ≤ K and B ≤ K gives A + B ≤ 2K, tight at n = d = ε = 1. Strict B < K and A + B < 2K are limited to ε < 1 and εn < d under the theorem hypotheses. |
| P1.1 | Lines 89–90 and 2039–2043 describe the oracle conditions as sufficient. The counterexample remains intact. |
| P1.5 | Lines 150–166 and 4879–4886 limit the rounded variance result to two conditional cases, with C₃ = 1, an assumed noise envelope and no half-sample switch or private schedule derivation. R2.3 closes the comparison. |
| P1.6 | Lines 169–199, 5765–5787, 5883–5892 and 6303–6317 distinguish deterministic level moments from conditional scalar MSE budgets and specify the κ > 864 restart branch. Stochastic execution and end-to-end guarantees remain outside scope. |

I matched the archived source to the Round-2 SHA-256 and compared the code excluding comments and blank lines. Only the statement and proof of `remark1_dp_ac_sa_full_comparison` changed. No other Lean file under DPTheory references it.

Audited SHA-256 `42348a7f1258ff7fd51415883961ff09fc6db6805b8cdf4f7ffb1d8a278b0102`.
