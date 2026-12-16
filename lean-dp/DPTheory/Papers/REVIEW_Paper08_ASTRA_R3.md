# Paper 8 — Round 3 Lean sign-off

**ACCEPT** · 2026-12-16 · gpt-6.3-astra

Both Round-2 P2 findings are closed. No regressions found in the reviewed changes.

**Build and gate.** `lake env lean DPTheory/Papers/Paper08_TurnstileCountDistinct.lean` exited 0 with zero errors and zero warnings. All 999 local declarations passed the axiom allowlist ⊆ `{propext, Classical.choice, Quot.sound}`, including both generated unsafe constructor helpers and the generated partial helper.

**P2-5 — Full-item deletion (L94–104, L548–674).** `wipeItem` erases every update of the selected item and preserves all other timestamps. `ItemFullAddRemoveAdj` permits either direction, matching the paper at T125. `itemOneSidedAddRemoveAdj_not_implies_full` proves the Round-2 counterexample on two strict streams. `probApproxDP_itemFull_of_itemAddRemove` and `probPureDP_itemFull_of_itemAddRemove` retain normalization and the original budgets. A.1 still proves the stronger guarantee (L8883–8892). The guidance correctly directs A.5 to the full relation.

**P2-6 — Partial declarations (L10594–10643).** The gate checks `ConstantInfo.isPartial` separately, requires the expected suffix and a safe recursive parent with matching type and universe parameters, and rejects other partials. A separate Lean probe through L1544 identified `DPTheory.Paper08.dyadicPrefixNodesAux._unsafe_rec`. The full gate counted one generated partial helper, zero user partial definitions and zero opaque declarations.

Source SHA-256 `6ac7a6b913b276e584826e904657ddc6d5b9a740b1406f392b80933913c285eb`.
