# Paper 12 · Round 4 final sign-off

**ACCEPT.** All three [Round-3 findings](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/REVIEW_Paper12_ASTRA_R3.md) and the minor comments are resolved. Comparison with the digest-verified Round-3 source found no regressions in the reviewed changes.

The requested `lake env lean DPTheory/Papers/Paper12_MultiEpochPABI.lean` run exited **0** with **0 errors and 0 warnings**. The automated axiom gate passed all **1,600 declarations** with dependencies limited to `propext`, `Classical.choice` and `Quot.sound`. I did not run leanchecker.

Line numbers refer to the [audited source](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper12_MultiEpochPABI.lean).

1. **Theorem 4.2** (170–225, 8690–8721, 13303–13400). Global regularity is separate from the conditional product-law transfer. Both TV comparisons remain explicit inputs. Trajectory coupling, independence and endpoint identification remain outside scope. `dwCyclicChain_eq_dwAuxChain_of_le` covers both signs through T = n. `clockLocked_dp_lower_bound_from_auxDoubleWell_bits` chooses a common period of 1 + ∑ⱼ T_rem j, excluding repeat kicks.
2. **Checkpoint TV** (115–120, 4243–4249, 5689–5690). The overview now matches both proved steps, TV ≤ 2b ≤ 2√2 (θ + L/(σ√n)).
3. **Tilted neck** (17937–17948, 18184–18219, 18233–18234, 18392–18396). The exported `entropicNeckGibbsPert_neck_avoidance` proves a positive finite normalizer and strict normalized mass below 1/4 for d ≥ 17, n ≥ 1 and s > 0. The odds proof reuses it and retains d ≥ 33.
4. **Precision** (17073, 18960–18970, 19057–19072, 19280–19295, 19382–19387). The transport comment gives the √(m+1) norm bound. Witnesses distinguish separate short-horizon checks, unbounded Gaussian certificates, ideal-bit extraction, signed-pair sensitivity, base dissipativity and cube existence versus the conditional Gibbs bound.

Audited SHA-256 `2fa788454b71607c5a37c05b05818de074245c103859155019155aa836073e44`.
