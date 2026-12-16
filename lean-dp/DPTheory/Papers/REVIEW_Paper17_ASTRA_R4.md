# Paper 17 · Round 4 final sign-off

**ACCEPT.** All Round-3 minor findings are closed. No regressions found in the reviewed changes.

The requested `lake env lean DPTheory/Papers/Paper17_SyntheticInference.lean` run exited 0 with 0 errors and 0 warnings. The final gate passed for 1,041 declarations with zero exemptions. Only `propext`, `Classical.choice` and `Quot.sound` were allowed.

- **Clipping (16630–16636)** — Vanishing of the three terms suffices. The text distinguishes unbiased symmetric clipping at zero from possible bias at nonzero shifts.
- **Proposition 1 (20088–20105, 20254–20313)** — `prop1_part1_consistency_of_weak_ui_prob` requires `[IsProbabilityMeasure μ]`, joint bounded-continuous tests and one tail cutoff per ε. It proves real-valued convergence and qualifies event measurability separately.
- **Scope (65–142, 18278–18309, 20546–20593, 20858–20862)** — The header and theorem documentation identify fixed-latent joint privacy as a separate premise, supplied scores and `hdiff_under` as assumptions, and both squared-loss integrability requirements for real risk.
- **Poisson sampling (9584–9590)** — The mixture comment now points to `poissonSubsampleCurve` and its properties. No stale `poissonSubsampleOp` reference remains.
- **Transport (15338–15511)** — `theorem3_part3_joint_private_transport_ipm_integrable` proves integrability of the actual loss over particles and of the successive expectations over the private mean and dataset.

I compared the source against a snapshot matching the Round-3 SHA-256. All prior statements, proofs and gate code are unchanged. The diff adds two theorems, two axiom prints and documentation edits. This focused audit did not rerun the Round-3 probes or leanchecker.

Reviewed SHA-256 `2bcf6813cffa40dc431fa5dc7746c9f41fa746256971c68a0a412db0217dd746`.
