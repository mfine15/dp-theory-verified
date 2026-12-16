# Paper 9 · Round 3 sign-off

**ACCEPT** for the stated scope. All three Round-2 findings are resolved. No regressions found against the SHA-256-verified Round-2 source.

- **Theorem 5** (lines 134–139, 7885–7919) correctly describes the real-coefficient analytic result and relative complement state bound. The BLT applications bound the left factor separately. Scope identifies the omitted complex, McMillan-degree and rational-continuation claims.
- **BLTs** (lines 89–107, 125–133, 10930–10947, 11041–11078, 11116) count terms as upper bounds on active poles, allowing zero weights and repeated locations. EMA and prefix sums export separate cost bounds of `11 H_a` and `(374/10) γ_F` for the same factors. The unsupported chain is gone. Windows improve to `11 H_w`. The general constant remains 70000.
- **Theorem 3** (lines 49–58, 149–160, 3717–3725) states a finite quantitative separation. The fixed-matrix case requires `1 ≤ r`, `4r ≤ T` and covers every `2s ≤ r`. Scope distinguishes omitted equalities, matching bounds and asymptotics.

**Lean verification** — `lake env lean DPTheory/Papers/Paper09_MatrixFact.lean` exited 0 with zero errors and zero warnings. The final gate (lines 12456–12483) checked all 1,049 declarations. Every axiom dependency lies in `{propext, Classical.choice, Quot.sound}`. The gate rejects unsafe declarations, custom axioms, opaque declarations, implementation overrides and externs without exemptions. Only internal names ending in `._unsafe_rec` are exempt from the partial check.

Reviewed SHA-256 `d5938302721a8908b3436eb4a7ca43b2df2b13e565ba7c017d175c4fba03433a`.
