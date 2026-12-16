# Paper 1 · Round 3 Lean sign-off

**ACCEPT** within the declared statistical and measure-theoretic scope. No regression found in the Round 2 checks revisited here.

- **Lean 4.37.0** · `lake env lean DPTheory/Papers/Paper01_TwoTroppSoS.lean` exited 0 with 0 errors and 0 warnings. All 51 selected axiom prints and the final gate passed. All 919 declarations depend only on a subset of {propext, Classical.choice, Quot.sound}. The gate found no unsafe, partial, opaque, extern or implemented_by declarations.
- **Vadhan 7.9** · Lines 29–32, 92–106, 11444–11454 and 11589–11602 limit the claim to privacy, accuracy and sample complexity for the idealized measurable mechanism. The sublinear theorem retains the three textbook hypotheses and proves n(d)/d → 0. Polynomial runtime, SDP implementation, finite-precision sampling, output bit size and query time are explicitly outside scope.
- **P2-7 closed** · Corollary 1 states the 1/ε² dependence without claiming optimality (line 6407). The ramp loss is piecewise linear and (4/α)-Lipschitz (line 7762). Emphatic punctuation is gone.

Default-build integration remains intentionally deferred until all 17 papers finish.

Reviewed source SHA-256 `c9d8f47f6bde9da48747a0224c0052c9ef3e6b06f44f2ad8a44ef8fd02f3f8e6`
