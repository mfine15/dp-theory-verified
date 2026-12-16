# Paper 8 — Round 2 Lean sign-off audit

**MINOR REVISION** · 2026-12-16 · gpt-6.3-astra

All P0 and P1 findings are closed. Theorems 1, 2 and A.1 retain their substantive guarantees. Two P2 issues prevent a clean sign-off. The proposed exact item relation still permits deleting only some updates, and the gate reports zero partial declarations despite one compiler-generated partial helper. Neither issue invalidates the upper bounds or expands the proof axiom set.

Reviewed [Paper 8](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper08_TurnstileCountDistinct.lean) against the [Round-1 report](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/REVIEW_Paper08_FABLE.md) and [paper source](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob10_book.tex). The 10,527-line Lean source had SHA-256 `c4b673a6786f72c6263efdac6f9b329dd259ad5cb3c8f37dc9be34b7ed04c0f9`. I also compared it with the archived Round-1 source matching the reported hash.

## Build and independent audit

- Lean 4.37.0 ran `lake env lean DPTheory/Papers/Paper08_TurnstileCountDistinct.lean` with **exit 0, zero errors and zero warnings**. All 45 printed axiom lists contain exactly the three allowed names.
- I compiled the same source to a temporary module and enumerated its own declaration table. The **989** roots comprise 782 theorems, 198 definitions, 2 inductives, 5 constructors and 2 recursors. An independent traversal of types, theorem and definition bodies, opaque dependencies, inductive families and recursor rules visited **52,535** constants. The union of reachable axioms was exactly `{propext, Classical.choice, Quot.sound}`. There were no missing constants. This traversal did not call `Lean.collectAxioms`.
- There are no local axiom or opaque declarations, externs, user unsafe or partial definitions, or user implementation overrides. The only two unsafe definitions and implementation mappings belong to the generated `ctorIdx` implementations for `TurnstileEvent` and `PresenceMode`. The generated partial definition is discussed below.
- A comment- and string-aware scan found no prohibited source constructs, `sorry`, `admit`, `native_decide`, option overrides or hidden formatting characters. The gate is the final command through L10527. No full-Mathlib kernel replay was run.
- The [scratch sweep and probes](/tmp/p08-r2.YIeJphbB/Verified.lean) passed together, exit 0. For a singleton universe and T = 2, `old_attack` proves the old conclusion at arbitrary ε, error and failure thresholds using zero measure. `blocked` refutes that same witness directly from mass on the whole space, independently of the module's negative control. `actual` extracts mass one on every stream from A.1(2) at ε = 1 and β = 1/2. The other three probes prove the item separation and both privacy transfers. All six proofs use only the allowed axioms.

## Round-1 disposition

Line references use L for the reviewed Lean file and T for the TeX source.

| Finding | Result | Evidence |
|---|---|---|
| P0-1 | Closed | A.1(2) requires `ProbPureDP` for both item and event adjacency (L8786–8795). The Dirac and noisy branches supply probability measures. L10198 excludes zero on every nonempty input domain. |
| P1-1 | Closed for scope | L26–99 inventories the results and explicitly defers A.2–A.5 including Corollary A.4, Remark A.6, B.1–B.2, C.1–C.2, D.1(3), Remarks D.3–D.4 and Lemma 1(4). It records discrete Laplace, offline public input, the additive constants and deferred Lake and root imports. The separate item-adjacency description needs correction below. |
| P1-2 | Closed | L3621–3635 requires validity of **both** neighbors. All four savings predicates use the corresponding restricted relation. L6275–6301 and L7297–7304 prove both handoffs strict even when the activation vector is known good only for the first input. L10211 separates restricted privacy from unrestricted privacy for every δ′ < 1. |
| P2-1 | Closed | L3768–3811 places one positive C after ε, β, d and before U and T. L7933–7938 constructs it independently of U. Universes are linearly ordered `U : Type`. |
| P2-2 | Closed for event replacement | L3592, L8984 and L9002 preserve accuracy at (2ε, (1 + exp ε)δ) or pure 2ε. These are transfers with explicit budget loss. For a target budget one may start at ε/2 and δ/(1 + exp(ε/2)). L3646 proves the intermediate no-op stream valid. L8185–8275 uses ε/2 and d + 2 to preserve the exponent and target budget for Theorem 2. |
| P2-3 | Closed | L3043 and L3180 identify advance access to the oblivious public stream. Theorem 1 still concerns only private-phase privacy and all public-phase outputs (T250–263). |
| P2-4 | Closed | L9322–9386 proves Mathlib variance via the zero mean, the exact expression from T983–1001, bounds with constants 3/8 and 1 for q ≥ 1/2, and the scaled limit 1. The filter restricts α to positive values approaching zero, so the fallback branch cannot prove the limit. |
| P2-5 | Open, minor | The one-sided relation permits partial removal. See the counterexample below. |
| P2-6 | Partly closed | The gate checks both compiler helpers and rejects both old bypasses. Its claim of zero partial declarations needs qualification below. |
| P2-7 | Closed as groundwork | L503 bounds cumulative absolute changes in distinct count by total flippancy. The header clearly excludes A.2 and A.3. |
| P2-8 | Cleanup reviewed | The working note is gone, docstrings are toned down, and the A.1 rounding terms and absorption regime are documented. |

Section 6.4 adds five controls. Besides the zero-measure and strict-mode tests, L10257 rules out core exponent 1 for both models and both presence semantics, L10394 rejects a specific future-dependent mechanism, and L10416 supplies i.i.d. discrete Laplace noise at rate ε/T for every T ≥ 1 and ε > 0. Excluding exponent 1 does not settle whether any positive savings exponent exists.

## P2-5 — One-sided deletion still allows a shared occurrence

[T125](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob10_book.tex:125) requires **all** updates of one item to become no-ops. [L548–554](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper08_TurnstileCountDistinct.lean:548) calls its relation exact but allows equality at any timestamp, even on the selected item. Take the strict streams `[insert u, insert u]` and `[insert u, noop]` over a singleton universe. The first step satisfies the equality branch. Erasing all occurrences in either stream produces two no-ops, so neither direction gives the other stream.

Define `wipe u x t := if (x t).item? = some u then .noop else x t` and use `∃ u, y = wipe u x ∨ x = wipe u y` for the paper relation. Retain the broader predicates if useful. Correct L92–96 and L539–550, particularly the recommendation for future lower bounds. A.1 proves privacy on a superset of the required pairs, so both upper bounds survive. A lower bound for mechanisms subject to stronger privacy requirements need not transfer back.

## P2-6 — Gate accounting

The [gate at L10482–10527](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper08_TurnstileCountDistinct.lean:10482) now checks every root and verifies the compiler mapping for unsafe constructor helpers. I copied its exact text into three small scratch modules. A clean inductive passed. A recursive `partial def` failed on its opaque declaration, and a theorem named `a.ctorIdx._impl` proved with `sorry` failed on `sorryAx`.

The remaining issue is the literal success message “0 opaque/partial”. The gate rejects `.opaqueInfo` but never checks `ConstantInfo.isPartial`. That flag is true for exactly one definition, `DPTheory.Paper08.dyadicPrefixNodesAux._unsafe_rec`. Lean generates it for the structurally decreasing [definition at L1437](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper08_TurnstileCountDistinct.lean:1437). It was present in Round 1 as well. This is a reporting gap, with no evidence of a user-written partial definition or an unchecked proof.

Count partial flags separately, validate the generated helper against its parent and expected compiler name, reject unexpected partial definitions, and report one generated partial helper and zero user partial definitions. Keep all helpers in the axiom traversal.

**Sign-off condition** — Correct the item relation and associated lower-bound guidance, and make the gate's partial count accurate. No change to the main mechanisms is indicated.
