# Paper 14 · Round-3 Lean sign-off audit

**Verdict: ACCEPT.** Round-2 P1.2, the only open item, is resolved. Every blackboard and sequential theorem now holds on arbitrary standard Borel message spaces. I instantiated them on `𝒵 = ℝ` with concrete private protocols, including a blackboard protocol in which every transcript has probability zero. I found no regression and no blocking issue. Two non-blocking notes are at the end.

Reviewer: `claude-fable-5-2`. L = `Paper14_LDPHierarchy.lean`, T = `sources/prob16_book.tex`. Scope is the paper's lower-bound half. The header (L52–62) still correctly excludes the upper bound, the separation corollaries and the SCO encoding.

## 1. Build and axioms

| Check | Result |
| --- | --- |
| `lake env lean DPTheory/Papers/Paper14_LDPHierarchy.lean` | Exit 0, 0 errors, 0 warnings |
| In-file gate (L9376–9399) | Passed, 580 local declarations |
| Independent constant walk, not using `Lean.collectAxioms` | All 580 module constants, 49,128 reachable constants, axioms exactly `propext`, `Classical.choice`, `Quot.sound` |
| `implemented_by` / `extern`, custom axioms, opaque or unsafe constants | None |
| Partial constants | Only the compiler companion `BlackboardProtocol.execPrefix._unsafe_rec` |
| Source scan: `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `set_option`, macros | No authored use. The only hits are inside the gate's own code and messages |
| Anything after the gate | Nothing. The gate's final `logInfo` (L9399) is the last line of the file |
| `leanchecker` on this module only, with imports trusted | Exit 0. No full-Mathlib replay was run |

## 2. Round-2 P1.2: standard Borel messages — resolved

**No leftover restriction.** I scanned the typeclass binders of all 580 compiled declaration types. `Fintype` occurs only on the data domain `𝒳` and on auxiliary index types (`𝒳'`, `α`, `ι`), never on `𝒵`. `Finite`, `Countable`, `DiscreteMeasurableSpace` and `MeasurableSingletonClass` occur on nothing. The one `DiscreteMeasurableSpace` in the source (L3906) is a local instance on the finite `𝒳` inside a proof, which is legitimate.

| Declaration | Line | Requirement on `𝒵` |
| --- | --- | --- |
| `BlackboardProtocol`, `SeqLDPProtocol` | 3447, 5957 | Measurable |
| `transcriptLaw_eq_adaptivePi` | 3894 | Standard Borel, nonempty |
| `proposition_4_1_blackboard`, `unified_blackboard_pure_ldp_contraction` | 7510, 7736 | Standard Borel, nonempty |
| `staircase_blackboard_pure_ldp_lower_bound` with `_avg`, `_public_coins`, `_public_and_est_coins` | 7779–7918 | Standard Borel, nonempty |
| `transcriptLaw_eq_channelMix_data` | 6160 | Measurable |
| `one_sided_clip_approx_ldp_kernel`, `exists_clipped_simulation` | 2410, 6770 | Countably generated |
| `proposition_4_1_sequential`, `unified_sequential_pure_ldp_contraction` | 8317, 8600 | Standard Borel |
| `staircase_sequential_pure_ldp_lower_bound` and its three variants | 8631–8751 | Standard Borel |
| `staircase_sequential_approx_ldp_lower_bound` and its three variants | 8814–9235 | Standard Borel |

**The proof was rebuilt, not relabelled.** The positive-atom argument that blocked Round 2 is gone.

- The reference round kernel is a disintegration of the joint step law via `condKernel` (L3768–3793).
- Posterior ratios are Radon–Nikodym derivatives. They are replaced by a jointly measurable version that is bounded and mean-one everywhere, and proved to agree almost everywhere (L3689–3760, L5180 on, L5356–5562).
- Conditional independence (T Step 1) is proved by induction with a monotone-class extension to history-dependent sets (L4186–4910). Marginal consistency and the product factorization follow (L5253–5947).
- The KL chain rule and TV telescoping are integrated over histories, with measurability of `a ↦ klDiv (κ a) (η a)` proved for kernels (L3215–3387).
- Clipping yields a density jointly measurable in history and message (L2410), so the simulated protocol is a genuine `SeqLDPProtocol`. This matches the adaptive clause of Lemma A.1.

### Probe on `𝒵 = ℝ`

The probe compiles with exit 0, and the ten results whose axioms I printed use only the three allowed axioms. `ℝ` is checked to be standard Borel and uncountable.

- **Blackboard protocol `bb n d`, two rounds.** User i holds a persistent tape (uᵢ, vᵢ, bᵢ) with uᵢ, vᵢ uniform on [0,1] and P(bᵢ = 1) = 2/3. Round 1 sends `uᵢ + 2·1[yᵢ ⊕ bᵢ]`. Round 2 sends `vᵢ + Σⱼ z¹ⱼ`, so it depends on everyone's actual messages.
  - `bb_dp`: the full transcript is pure (log 2)-DP, for every number of users.
  - `bb_null`: with at least one user, every single transcript has probability zero, so a positive-atom argument would say nothing here.
  - `loc_dep`: the round-1 message law changes with the private label, so the channel is not trivially constant.
- **Sequential protocol `sqp d`.** User 1 speaks in round 2 only if user 0's real-valued message exceeded 1, through a channel shifted by that message. Both the batch and the kernel depend on a continuous history.
- **Theorems applied to these protocols.** The transcript factorization, the sequential data-mixture bridge, the clipped simulation, and both versions each of Proposition 4.1 and its staircase specialization.
- **Randomness wrappers.** The public-plus-estimator-coin theorems for blackboard, sequential pure and sequential approximate privacy typecheck with both coin spaces equal to [0,1]-uniform reals. The blackboard case uses k = 1, L = 2, which covers the `k ≠ L` constant.

The main bounds give concrete impossibility results for **every** ℝ-valued two-round protocol at L = 2, d = 8, ε = log 2:

| Model | Proved: success ≥ 2/3 on all targets is impossible for | Paper's bound |
| --- | --- | --- |
| Blackboard pure, any tape space | n ≤ 42 | 42.67 |
| Sequential pure | n ≤ 85 | 85.33 |
| Sequential approximate, nδ ≤ 1/100 | n ≤ 81 | 81.92 |

These are sharp to the integer against the paper's formulas, so they also confirm the constants.

**Limit of the probe.** It shows the privacy and model hypotheses are satisfiable on ℝ, and that the bounds have content there. It does not build a protocol that succeeds with probability 2/3. That would be the paper's upper bound (Theorem 1.5(1)), which is outside this module.

## 3. Regression check

No regression found against the Round-2 list.

- **Finite messages.** The old setting is a special case: Lean infers `StandardBorelSpace` from finite (or countable) plus discrete.
- **Models.** Blackboard privacy is still Hamming `PureDP` of the actual full transcript (L3578). Tapes remain arbitrary probability spaces reused across rounds. Sequential batches remain adaptive and disjoint.
- **Proposition 4.1.** The family still has a full-support reference, floor ρ allowing 0, and the single-test-function spectral condition (L7249–7282). The constants match T320–323.
- **Constants.** `8L²/(3kC_ε(e^ε−1)²)`, `8L²/(3·min(1,2e^{−ε})(e^ε−1)²)` and `8L²/(25 sinh²(ε/2))` match T137–146 and T484–488, with the strict threshold `1/(8L²)`.
- **Public and estimator coins.** Premises are still per-seed privacy and per-target integrated success, reduced to a single seed only on the prior average.
- **Earlier fixes.** The extended-real Bregman–KL inequality (L663), round-specific Fourier bound (L1748) and data-law bridge (L6160) are intact.
- **Counts.** The file now prints 62 axiom sets, against 63 reported in Round 2, and has 580 local declarations, against 588. I could not diff against the Round-2 file. This does not affect soundness, because the gate and my walk cover every declaration.

## 4. Non-blocking notes

1. **One message type for all users and rounds.** The paper allows a different space `𝒵_{i,t}` for each user and round, while the structures use one `𝒵`. Nothing is lost: finitely many nonempty standard Borel spaces embed measurably, with measurable left inverses, in their product, which is standard Borel. I checked those facts in Lean, but not a full protocol translation. A one-line docstring remark would help.
2. **Private curator coins (carried over from Round 2).** T98 models a curator as an extra user with constant input. The wrapper at L7876 covers curator coins only if privacy holds after fixing them, as its docstring says. Otherwise, counting the curator as a participant gives the bound for n + 1 rather than n. Adding this to the header's scope section would make it easier to find.

## Evidence

Lean 4.37.0, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. No `.lean` file, `lakefile.toml` or earlier review was modified. The Lean hash was the same before and after the audit.

| File | SHA-256 |
| --- | --- |
| `Paper14_LDPHierarchy.lean` | `ed460d9f3a97d2552b27678b5464ca44f91590cf7478b3f6eebca6398900ed47` |
| `REVIEW_Paper14_ASTRA_R2.md` | `c7ee9649125eff79fcbf18b1c61e21634328ea6229e9e770ba3bf73f9f37d092` |
| `prob16_book.tex` | `dad9b40516c6e7978dc9ca9d31b5d9842afe6c84125ef9661e75318e39e1e9ba` |
| `probe.lean` (ℝ instantiation) | `79925a4503187ba8cd0e7eb37c06f0e718743b10d8b115eea15d66685bdb564f` |
| `audit.lean` (axiom walk, binder scan) | `64cd4dcaa1c2bc2320e501f09459efa23cf4dbc3f8c4f2d10f6e5669652ee9fe` |
| `misc.lean` (subcases, product embedding) | `109baf67d2530682162af492ff266b9df46cd0efdf2b4d89521d93a891dee626` |

The probes and their runner `run.sh` are temporary files in `/tmp/claude-1000/-home-mfine--t3-scratch-2026-12-16-act-as-the-review-sub-b5228d0c/7cfb920d-2266-4069-8de6-1a15844c9dfb/scratchpad/`. Copy them out if you want to keep them.
