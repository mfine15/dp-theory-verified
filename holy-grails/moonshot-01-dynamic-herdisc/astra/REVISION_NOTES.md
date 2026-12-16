# Revisions responding to REFEREE_NEON

All nine findings are addressed in [SOLUTION.md](SOLUTION.md) and [verify.py](verify.py). The unrestricted event-level exponent remains open.

| Finding | Location | Resolution |
|---|---|---|
| P1-1 | §3, Theorem 2 and offline corollary | Scoped the infimum to causal mechanisms and separated the unrestricted program. Explicit lower and upper certificates prove strict gaps for uniform prefixes of sizes 2 and 4 at $s=1/\sqrt n$. The verifier checks the separating inequalities with integers. The report's numerical optimizations are unnecessary. |
| P1-2 | §2, adaptive Gaussian lemma and §6, upper bound | Proved the conditional density and exponential martingale identities for measurable nonlinear causal maps, including both calibrations. Applied the lemma to completed capped nodes and simulated prefix feedback. |
| P1-3 | §5, release schedule and adaptive finite games | Fixed inputs before any same-date outputs. Coupled fixed and interactive executions on the same randomness through the first label mismatch, preserving the full hidden state and integrating over each rounding fiber. |
| P1-4 | §6, known rates and §8 | Attributed the preliminary rates inline to 2306.06723 and 2408.11637. Added DNPR, Chan–Shi–Song, Fichtenberger–Henzinger–Upadhyay, Dagan–Kur, Bun–Ullman–Vadhan, Steinke–Ullman and Durfee–Rogers. |
| P2-1 | §6.1 and verifier | Tested promotion-order rows and prefix Gram matrices across diverging streams, normalized both orientations separately and together, and checked nonzero reconstruction with combined left bound $2B$. Added two-step adaptive LP tests, exact stateful rounding enumeration and deterministic Gaussian quadrature with history-dependent shifts. |
| P2-2 | §6.1, heavy coordinates | Bounded promotion rank by H and level by $T+1$. The verifier drops larger levels with zero masks, including on opposite-sign streams. |
| P2-3 | §6.1, distance convention | Explained column contraction under intrinsic strict distance and equality of distances on the lower-bound neighbors. |
| P2-4 | §4 | Recorded both lower bounds for $R_*$ and the peeling and midpoint guarantees at $\varepsilon=1/n$. |
| P2-5 | §5, adaptive finite games | Used nested prefix subspaces for causal transition ratios, proved path normalization by backward summation, and allowed equal streams with zero privacy charge. |

## Validation

Running **python3 -B verify.py** in this directory returned **PASS** with exit code **0**, including 47,103 secant checks across positive, negative and combined orientations. The LP and quadrature checks are numerical. The prefix gap certificates use exact integer comparisons.
