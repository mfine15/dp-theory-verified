# Paper 14 · Lean 4 and mathematical faithfulness review

**Verdict — MAJOR REVISION for equivalence to the paper.** The finite, fixed-public-seed staircase results pass the kernel and constant checks. The repaired blackboard privacy condition is present. The main obstacle to applying these theorems to the paper is the success quantifier after fixing public randomness. There are also substantive restrictions on message spaces and the family of distributions in the contraction theorem.

Line references below use **L** for `DPTheory/Papers/Paper14_LDPHierarchy.lean` and **T** for `sources/prob16_book.tex`. The report evaluates what this module establishes on its own. No Lean file was edited.

## Prioritized findings and fixes

### P0 — No kernel failure, circular premise, or false numerical bound found

The full-transcript repair passes. Neither protocol collapses to a one-round model. No lower bound assumes its own conclusion, the needed KL estimate, or the existence of a successful hybrid. The finite-case proofs do substantive work. The P1 findings concern which protocols and families those proofs cover.

### P1.1 — Public randomness is missing from all three final theorems

**L2885–2889, 3812–3824, 5094–5099, 5668–5673, 5728–5734 vs T80, 86–89, 98–103, 137–146, 423, 484, 492.** Each Lean theorem takes one protocol and one deterministic transcript estimator, both fixed before the target. For a fixed seed this is exactly the right privacy model. It is also appropriate for the fixed-seed contraction at T320. The final accuracy assumption, however, requires that same fixed pair to succeed for every target.

Write `s(u,j)` for success conditional on seed and target. The paper assumes `∀ j, E_U s(U,j) ≥ 2/3`. It obtains `∃ u, Avg_j s(u,j) ≥ 2/3`. Applying the current fixed-seed lower bounds directly would require `∃ u, ∀ j, s(u,j) ≥ 2/3`. Three equally likely seeds with success rows (0,1,1), (1,0,1), (1,1,0) disprove that quantifier exchange. This is a logical illustration, not a purported violation of the lower bound. Independent private coins cannot simply be declared a common seed. Publishing a seed in round one also loses its availability before the first messages.

**Fix first.** Extract fixed-seed theorems with prior-average accuracy as input. For pure privacy, use the statements at L5112–5115 and 5686–5689 as premises and retain the proofs from L5120 and 5694. For approximate privacy, sum the difference inequality at L5775–5779 over targets before subtracting `nδ`. Feed the resulting average directly to L6016–6028. Preserve the current statements as corollaries. Then add wrappers for a probability law on seeds, seed-indexed protocols and estimators, measurable conditional success, and privacy for each seed. Exchange the finite target sum and integral and select a seed with average success at least 2/3. Include independent estimator coins in that averaging where appropriate. This also handles a curator with independent private coins by fixing its random tape and reconstructing its messages from history, provided the privacy guarantee used after fixing is justified. T98's dummy-user formulation otherwise needs an explicit extra data-free participant whose messages do not cost another sample.

### P1.2 — Standard Borel messages are outside the interactive proof

**L2985–2997, 3020–3022, 3038–3061, 2757–2764, 2830–2837, 3849–3857, 4057–4087, 4321–4329, 4741–4744, 5090–5092, 5360, 5666, 5726 vs T80, 98–110, 330–383, 454, 475–479.** All three final results require finite discrete messages. Even countably infinite messages are absent. The blackboard results also require finite discrete private tapes with PMF laws. A common finite alphabet can encode heterogeneous finite alphabets by tagging. With finite inputs and histories, arbitrary independent private tapes can in principle be pushed forward to finite tables of responses for every possible input, round, and history. No such reduction is proved here. Neither observation extends the result to genuinely continuous transcripts.

Singleton factorization, sums over histories, and the positive-atom support argument are essential in this implementation. A nonatomic prefix law can give every singleton mass zero. The fixed-channel clipping lemma at L1874–1885 allows arbitrary measurable outputs, but L4086–4087 chooses densities separately for each history. Measurability in the output at each fixed history does not prove joint measurability in history and output. Even the bare sequential structure lacks measurability fields for the batch and history-dependent kernel outside the discrete setting.

**Fix.** Qualify the overview at L13–31 and the “any protocol” claims at L4731–4739, 5082–5087, 5353–5358, 5661–5664 and 5717–5724 immediately. For full coverage, implement measurable history kernels and batch selection, conditional independence and posterior bounds almost everywhere, integrated KL/TV chain rules, measurable clipping for kernels and measurable success events. Alternatively prove a reduction preserving round count, privacy, and limiting success. Simply quantizing an already-produced transcript preserves privacy but may leave later messages dependent on hidden unquantized history. A reduction must address that dependence.

### P1.3 — Proposition 4.1 is implemented only for staircases at transcript level

**L29–31, 2143–2169, 4731–4760, 4763–4773, 4950–4977, 5353–5388 vs T309–325, 423–429.** The source quantifies over finite domains, full-support reference laws, prefix families, a density floor ρ and spectral bound κ. Lean fixes `StaircaseSample d`, the uniform law, `truncProb`, ρ = 1/2 and the staircase κ. Its constants correspond exactly to T425–427. The generic single-user theorem is useful but does not supply a generic adaptive transcript result. For example, an unrelated family with ρ = 0 cannot be passed to either unified theorem.

**Fix.** Package T311–319 as assumptions on an indexed family, parameterize the support, prefix and chain arguments by that family, and derive both displayed staircase results by instantiation. In the interim label both as staircase specializations. Export dependence on the first `m_k` indices directly in both conclusions. L4753–4754 and 5367–5368 expose only agreement through `L−1`, though L4500–4518 and 5253–5269 already prove the stronger result at `t = k`.

### P2 — Proof bridges, auxiliary scope, and documentation

1. **Sequential data semantics, L3852–3889, 3913–3922 vs T78, 86–89, 410.** The real law directly uses the product of active users' channel mixtures at each history. The fixed-dataset kernel is defined, but no equality connects its i.i.d. mixture to this law. The definition is mathematically justified by disjointness. For each fixed transcript, expand its likelihood as a product of local factors, including dummy indicators. Each input occurs in at most one active factor, so summing against the product input law factors exactly into L3887. Formalize that singleton equality and use measure extensionality. Keep the time-varying input sequence for the hybrid only.
2. **Auxiliary scope, L365–376, 546–557 vs T273–290.** Both conditional Bregman results use common positive lower and finite upper bounds. The source permits positive integrable functions with potentially infinite KL or upper bound. The bounded version suffices here. State the restriction in the overview or give an extended-real inequality with a separate finite-integral case. Dropping bounds while retaining unrestricted real integrals and `.toReal` would be unsound mathematically.
3. **Stronger intermediate statement, L1512–1530, 1700–1714 vs T230–235.** The comment displays both Fourier bounds. The theorem exports only the uniform last-round denominator. Expose the sharper round-specific inequality before applying binomial monotonicity and derive the uniform version from it.
4. **Source numbering, L22, 30, 882, 4200, 5082, 5661, 6111.** T19–26 put remarks on the shared theorem counter. The scope remark at T108 is 1.3, the staircase definition at T113 is 1.4 and the hierarchy theorem at T127 is 1.5. Update the stale references or use the TeX labels `def:staircase` and `thm:staircase`.
5. **Coverage wording, L13–31, 6057–6118.** List the proved lower-bound parts explicitly. The constructive upper bound (T131–135, 175–206), separations (T165–173), and SCO results (T521–609) are outside this module. Their absence is not a defect in the requested lower bounds. Replace “Exhaustive #print axioms” with “Selected #print axioms and exhaustive local gate.” The 47 print commands and the 477-declaration gate do different jobs.

## Kernel and trust evidence

Executed from the requested project with the installed Lean 4.37.0 release, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`.

```sh
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper14_LDPHierarchy.lean
grep -nEw 'sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|partial|opaque' DPTheory/Papers/Paper14_LDPHierarchy.lean
```

- **Exit 0**, no errors or warnings. All 47 printed axiom reports stayed within the allowlist. The terminal gate reported 477 local declarations checked, zero unsafe declarations and zero custom axioms.
- Whole-word grep hit only diagnostic strings at L6127, 6129, 6133 and 6137. Substring matches also include “admits” at L5147 and the plural “axioms” in the audit section. No source declaration or tactic uses any listed escape.
- L6121–6137 is the final command. L6125 iterates the checked environment's entire second-stage map without a name or visibility filter. L6126–6129 reject unsafe and local axiom declarations. L6130–6133 collect transitive axioms per constant and compare exact names against L6123's array `{propext, Classical.choice, Quot.sound}`. L6135 rejects an empty scan. There are no later definitions. Imported constants are not all independently scanned, but their axiom dependencies enter through Lean's collector. This check relies on the installed Lean toolchain and imported artifacts, including their axiom metadata. It is not a clean rebuild of all imports.
- **Independent coverage test.** I piped the unchanged source plus a diagnostic command into `lake env lean --stdin`. The kernel map and `getLocalConstantInfos` both returned 477 names. Both set differences were empty, with 227 names recognized by `isPrivateName`. No local opaque declaration appeared. See the installed Lean sources `Lean/Environment.lean` 902–903 and 1360–1367, `Lean/Data/SMap.lean` 99–100 and `Lean/Util/CollectAxioms.lean`.
- **Generated partial code.** There is exactly one partial definition in the elaborated module, `BlackboardProtocol.execPrefix._unsafe_rec`, generated from L2896–2901. This is absent from the source grep. A second stdin check confirmed that `execPrefix` itself is safe and total. Scanning every local type and value with opaque bodies included found only the helper's self-reference to that helper. Lean generates this executable companion in `Lean/Elab/PreDefinition/Basic.lean` 285–300. `Lean/Declaration.lean` 429–441 distinguishes `.partial` from `.unsafe`. The gate covers the helper's axioms but does not ban partial definitions. **P2** — If a separate source-level policy against authored partial definitions is desired, report `ci.isPartial` separately and check the provenance of compiler companions. Do not equate this artifact with a proof hole or claim zero elaborated partial declarations.

## Detailed audit by proof range

### Privacy, adaptivity, and actual execution

**Blackboard — pass for the represented model.** The actual identifier is `DPTheory.Paper14.BlackboardProtocol.IsPureLDP`, without “LDP” in the structure name. L2885–2906 assign each user one private tape and pass that same tape, its own input, and the entire previous board to its round function. The simultaneous update cannot see another current-round message. L2991–2997 push the product of independent private PMFs through full execution and certify a probability measure. L3001–3002 apply `PureDP prot.transcriptMeasure HammingAdj ε` to that fixed-profile law. In `DPTheory/Defs.lean` 59–60, 78–79 and 237–239 this means all ordered profiles differing in at most one coordinate and every measurable transcript event. Equality of profiles is harmless for nonnegative ε. L3065–3067 mix over i.i.d. samples only for learning. Privacy is evaluated before that mixture. This is the repaired T98–110 semantics.

Two checks distinguish the models. Sending an independent fair bit R followed by R XOR a sensitive bit has private individual marginals but disjoint full-transcript supports for different bits. L3002 rejects it. Conversely, a user can send one randomized response and later copy it, while another user echoes the previous board. The complete transcript is a postprocessing of the response, so this interaction needs no second privacy charge. These are mathematical checks of the definition. T110's continuous echo example is outside the finite Lean types.

**Derivation of posterior bounds — pass.** L2923–2932 characterize the event of actual execution by simultaneous per-user compatibility, with the same private tape throughout. L3020–3107 factor the fixed-profile and mixture probabilities and normalize local likelihoods. L3010–3016 and 3129–3163 obtain prefix privacy by postprocessing and apply it to updated neighboring profiles. L3135–3145 ensure positivity before cancelling other factors. This use of a fixed candidate transcript to evaluate a likelihood never replaces the privacy hypothesis with privacy against frozen messages. L3232–3327, 3359–3384 and 3406–3458 construct the next-message posterior, prove marginal consistency and extend each supported next message to a supported vector.

**Null histories and KL — pass.** L3107, 3326, 3361 and 3500 supply fallback values. L3495–3565 build normalized user transitions and their product. L3604–3807 derive equality with the original i.i.d. law. L4522–4530 prove the support direction needed for expectations under the hybrid. L4638–4729 prove finite user KL and the required lower bound on the normalizer, including its value 1 for `k = L`. L4798–4861, 4934–4937 and 4978–5021 handle null histories or establish positivity before using ratios. No replacement of an on-support transition by a dummy law was found.

**Sequential — pass with the data-law bridge noted above.** L3812–3824 permit both the active set and local channels to depend on the complete prior transcript. Disjointness is imposed along each path. For example, after querying user 0, the next batch can select user 1 or 2 based on user 0's message. L3831–3836 use all ordered input pairs via the relation `True`. In `DPTheory/Defs.lean` 217–218 and 228–229, `ApproxDP` quantifies over every measurable event, with additive δ as in T87–90. Probability is enforced by L3824 and nonnegative δ by L5729. Hence neither zero measures nor clamping negative δ can fake the theorem. The Lean condition also checks unused channel entries. They can be filled with a constant dummy law without changing execution. L3855–3859 and 3885–3889 actually emit the dummy for inactive users. L3915–3922 use `DPTheory/Composition.lean` 700–704, which appends a draw conditional on the previous transcript. L3840–3847 and 3927–4050 bound actual and expected participation along adaptive paths. No fixed partition or independent-round assumption is imposed.

### Mathematical ingredients and vacuity checks

| Lean lines | TeX lines | Audit result |
|---|---|---|
| 47–78, 84–158, 160–217 | 250–264 | The weighted mean is at least the positive lower endpoint. L172–189 expand variance and bound the second moment. L190–199 implement AM–GM. `bhatia_davis_fin_exp` divides by the actual mean, allows zero weights, and requires a normalized nonnegative law. The exact factor is `4 sinh²(ε/2) = exp(−ε)(exp ε−1)²`. It never assumes mean one. At ε = 0 both sides vanish. |
| 226–364, 365–624 | 266–293 | Correct scalar divergence, denominator `2 min(u,v)`, KL orientation and subtraction of the normalizer divergence. L472–476 establish finite KL before conversion. The boundedness restriction is P2 above. |
| 631–799, 878–984 | 115–121, 210–224 | Booleans encode the two signs. Embeddings select ordered distinct indices. The prefix of length `s+1` includes the current coordinate. The joint mass at full length is `2^(−d−1)(1+y f_j(x))`. The squared risk is the source's equivalent uniform squared distance. The density floor, normalization and prefix dependence are proved. |
| 1006–1108, 4267–4421 | 295–302, 430 | Strict risk threshold `1/(8L²)` is retained. A fixed predictor works for at most one last index per prefix. At least seven extensions exist. Weakening the average bound to 1/6 is legitimate. The estimator never receives the target. |
| 1110–1158, 1237–1410, 1415–1744 | 228–247, 328 | `q = (L+k−1)/k` with natural division. Lean round t uses history length t and truncation `m_(t+1)`. The first omitted suffix size is q. Equal-size fibers, weighted Cauchy–Schwarz, Bessel and the reciprocal-binomial sum give `3/(8L²D)`. The argument fixes one g for the whole suffix average. |
| 1752–1885, 1897–2134 | 447–479 | The reference is the original mixture. L1935–1946 move clipped mass toward the upper endpoint below unit mass and the lower endpoint above it. The normalized densities are in the desired interval everywhere. TV is at most δ. Joint measurability for arbitrary histories remains P1.2. |
| 2143–2291, 2299–2527 | 385–398, 500–512 | The pure proof centers at 1 using the posterior mean. Its spectral hypothesis is discharged at L4950–4966 in the blackboard application. The clipped proof centers at the actual mixture mean at L2461–2485. The floor is half that mean, cancelling the scalar factor 2. The proof does not substitute a generic pure-2ε contraction. |
| 2534–2871, 4057–4193, 5273–5351 | 400–419, 492–497 | The chain rule weights forward KL by the first law's history probabilities. TV telescoping uses the original law. `DPTheory/Information.lean` 236–239 divides Mathlib's TV distance by two. The simulation preserves batch rule and dummy and charges `nδ` once. |
| 4205–4266, 4426–4467, 4798–4861, 5459, 5851 | 423–436, 513–518 | Target averages are over all injections, grouped by the correct prefix. Pinsker uses hybrid-to-real KL, or hybrid-to-simulation KL. Global finiteness is proved separately, ruling out `ENNReal.toReal ⊤ = 0` as a shortcut. |

**Nonvacuity.** The main assumptions imply `2 ≤ L ≤ d`, hence there are targets. L5110–5111 and 5684–5685 construct nonemptiness. L1129–1143 give `m_k < L` and `q ≤ L` follows from L1119. Thus `d−m_(k−1) ≥ q`. L5135–5144, 5705–5714 and 6032–6048 verify positive denominators. For `n > 0` the δ restriction is identical to T484. At zero users the product form is defined, but target-independent output fails the packing test. This boundary cannot witness success.

There are genuine successful finite protocols for large n. For a mathematical witness, have every user send finite-alphabet randomized response to its entire sample in round one, then use dummy messages. On an alphabet of size M, the truthful weight is `exp ε` and each other weight is 1, normalized by `exp ε + M − 1`. Its distributional map is injective for ε positive. Distinct staircases have distinct Walsh prefix chains, so their output laws form a finite separated family. Nearest-law decoding of empirical frequencies succeeds uniformly with probability tending to one. This also embeds into the blackboard model via finite independent tapes and satisfies approximate privacy for δ = 0. This witness is an external mathematical sanity check, not an upper-bound theorem in the module.

## Independent reconciliation of the final constants

Let `D = choose(d−m_(k−1),q)`, `A = (exp ε−1)²`, `a = exp(−ε)`, `g = max(1/2,a)` and `S = sinh²(ε/2)`. Then `a/g = min(1,2a)` and `a/g² = min(exp ε,4a)` by L4471–4497. The pure success gap gives average KL at least `2(2/3−1/6)² = 1/2`.

| Result | Average KL upper bound | Required n | Source comparison |
|---|---|---|---|
| Blackboard pure, L4740–4760, 5054–5080, 5088–5145 | `3kn C A/(16L²D)` | `8L²D/(3k C A)` | T142–146, 427. `C = a/g²` for k < L and `a/g` at k = L. The factor k remains in both cases. |
| Sequential pure, L5359–5374, 5621–5659, 5665–5715 | `3n(a/g) A/(16L²D)` | `8L²D/(3(a/g) A)` | T137–140, 426. L5650 charges at most n active visits. |
| Sequential approximate, L5725–5736, 5767–5780, 5861–5863, 5977–6049 | `3nS/(2L²D)` | `8L²D/(25S)` | T484–488, 498–518. Since `4S = aA`, this equals `32L²D/(25aA)`. |

The simulation's success is at least `197/300`, so the KL floor is `2(197/300−1/6)² = 2401/5000`. L6029–6031 deliberately relax this to `2400/5000` before division. Multiplying by 2/3 yields exactly 8/25. The slightly stronger intermediate coefficient 2401/7500 is unnecessary for T486. The weaker pure corollaries at T139 and T144 follow from the factors being at most 1 and 2, respectively. They are not separate conjuncts in Lean.

As a supplement, I checked 12,285 parameter combinations with L from 2 through 40, all admissible k, d in {4L, 4L+1, 7L}, and ε in {0.001, 0.3, log 2, 1, 10}. The schedule, exact rational reciprocal-binomial comparisons for every round, and numerical exponential identities all passed. In particular k = 1 gives D = choose(d,L), and k = L gives D = d. No numerical test substitutes for a kernel proof.

## Review boundary

The highest-value change is the average-success interface followed by the public-seed wrapper. This would recover the public-coin finite-message lower bounds without redoing the contraction proofs. Full standard Borel coverage and a generic Proposition 4.1 remain separate obligations.

Reviewed SHA-256 digests

- Lean — `a52d9501db07391728ad360daa8ad9df570d241e92f032fe1eea381cc1ff04bd`
- TeX — `dad9b40516c6e7978dc9ca9d31b5d9842afe6c84125ef9661e75318e39e1e9ba`
