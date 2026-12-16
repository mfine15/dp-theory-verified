# Paper 02 — Round-2 Lean 4 sign-off audit

**Verdict — MINOR REVISION.** The Round-1 P0 is closed. I found no mathematical regression in the scoped predictor, Fejér witness, parameter bounds or universal ideal integer attack. The remaining P1.3 issue concerns the meaning of “executes exactly 3s oracle calls.” The implementation supplies the correct query schedule. The count proof measures a separately constructed list. A zero-evaluation control passes the same count test. Either narrow the execution claim or link the trace to the evaluations before signing off on that claim. The barrier witness comment also needs a small correction.

## Inputs and reproducibility

L denotes [Paper02_TwoPartyCDP.lean](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper02_TwoPartyCDP.lean). I checked the [Round-1 report](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/REVIEW_Paper02_ASTRA.md) against the current statements. The requested source filename `prob02_book.tex` is absent. T denotes [prob17_book.tex](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob17_book.tex), identified by both L20 and Round 1. Its SHA-256 is `40e468bf5aa98bb99ea650228d7ee6f76190418c58a07d9c395fae5ca5865c5a`, exactly the Round-1 source digest. The audit makes no claim about an unseen second source.

| Check | Result |
|---|---|
| Lean SHA-256 before | `396fb61de3b59f2de01a792daaebbe8812877ee11b12e7b44d38f191c83e742b` |
| Lean SHA-256 after | `396fb61de3b59f2de01a792daaebbe8812877ee11b12e7b44d38f191c83e742b` |
| Compiler | Lean 4.37.0, aarch64 Linux, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` |
| Required direct compile | Exit 0, 0 errors, 0 warnings, 71 explicit axiom prints and gate success on 690 declarations |

```sh
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper02_TwoPartyCDP.lean
```

I used temporary files under `/tmp/p02auditR2/` for the extra checks. No existing Lean source, Lake configuration or prior review was edited. I did not run leanchecker. This is ordinary Lean elaboration and kernel checking with the available imports, plus dependency and statement review. I did not independently rebuild or replay the imported libraries.

## Findings by Round-1 item

### P0 — The universal attack now follows from the protocol

**Closed for the ideal integer experiment.** T624–632, 653–732 and 738–755 are the relevant source passages. Unfolding the last conjunct at L7190–7198 leaves only Γ universally quantified. The ambient inputs are positive n and ε, 0 < η < 1/2, the floor bound and the quarter-root bound. The channel and its scale are fixed before Γ. At L7215–7219 the proof obtains the range of β and derives both attacker bounds. The variables named hp and hq there are local proof terms. Neither is an input. The scalar tradeoff at L5994 and the separately labelled components at L7342 would still be inadequate in isolation.

- **Coupling and accuracy.** L4953–5048 push the product of the vector and scalar laws forward to ((Y + ξ, z), z), with z = ⟨X,Y⟩ + e. A single scalar sample serves both views. The probability instance, projection equalities and probability-one diagonal rule out zero mass and independent resampling. L7202–7214 transfer the two privacy guarantees to those projections at ε and ε/2. L5051–5184 use the strict geometric tail at the floor and the complement of the output event. L5091 gives the stronger pointwise accuracy above 1 − δ_acc. The universal conjunction itself exports the uniform average above 999/1000.
- **Allowed information.** L6003–6083 type the revealed input and hidden reply by the mask. Γ has one independent mask law and an arbitrary reply PMF given Y, z, R and X_R. It can adapt to z and randomize. Hidden X and ξ are absent. The attacks at L6101–6119 have only their allowed inputs. L6124–6179 integrate the two conditional branch laws directly over independent uniform X,Y, the mask and the very same product noise law, expanding the channel map in place. The honest reply is Y on the hidden set. The erased reply uses precisely the z used for prediction.
- **Alice.** L6283–6433 split the statistic into m − 2d and a signed noise sum. Sign symmetry and subset projection apply for a fixed reply. The honest false-positive threshold is strict. For d > τ, a miss requires noise at least 2d − τ > τ, so an atom at τ cannot invalidate the bound. L6440–6572 swap the product integrals and finite reply sum with boundedness proofs. For fixed e the reply law is independent of ξ. This gives FP ≤ η/4 and TP ≥ β(1 − η/4). Lean defines p as TP − FP. If advantage is taken in absolute value, the signed bound implies the required lower bound immediately by x ≤ |x|.
- **Bob.** L6576–6719 use a bijection from X to (X_R, hidden product signs) for fixed Y,R. L6736–6834 prove the pointwise success inequality, using the error decomposition and |1 − 2d/m| ≤ 1 only when m > 0. L6875–6888 identify the first term as 1 − the same protocolBeta. L6889–6935 integrate the scalar tail over the entire erasure law, summing out the reply even when it depends on z. There is no conditioning of the tail on d ≤ τ. L6936–7157 reindex the uniform sum, group by attainable W, and obtain nonemptiness from image membership. At L7056–7099, z = ⟨X_R,Y_R⟩ + W + e makes the reply PMF constant on each fiber. Only after interchanging sums does the proof fix the changed subset for each reply. L7111–7116 use d ≤ τ(m) ≤ τ(n). Chebyshev bounds the joint small-change and bad-deviation event by η/4. The resulting q ≥ 1 − β − η/4 − η/4 combines with Alice's bound to give p + q ≥ 1 − η.

**Representation limits.** The two branch laws suffice for these conditional metrics. There is no sampled fair-bit joint transcript or separate proof of erasure probability 1/2. The honest output is a deterministic integer placeholder and does not enter either attack. Replacing a randomized honest output by a constant leaves every quantity here unchanged. This covers the relevant behavior of T629 without formalizing all AWEC output constraints at T148. Neither the absolute-value conversion nor a time bound for the attackers is an exported theorem.

### P1.1 — Empty hidden set

**Closed.** L6115–6119 return zero before division. L6400–6433 and L6777–6792 handle the empty sum, the false strict test and prediction of the zero Alice output. L7020–7032 also discharge the empty case inside the averaging argument. L7226–7338 prove β = FP = TP = p = 0 and q = 1 for every point mass on the all-revealed mask with arbitrary legal replies. The universal result also permits mixtures with mass there.

### P1.2 — Side information and oracle law

**Closed.** L393–490 justify bounded expectations under arbitrary PMFs by summability. L1364–1377 use W : Type* and equality of output distributions when revealed signs agree. L1533–1610 pair uniform conditional masks with actual Bernoulli laws and take independent products, retaining one shared baseline. L1879–1891 place the absolute value outside the mean flip gap. L2165–2184 preserve both strict comparisons and both sharper bounds at s = 2n. A PMF covers all distributions on the paper's finite strings, including countably infinite support. It does not purport to represent nonatomic side information.

L4588–4668 bind uniform Y to the conditional vector PMF on Fin n → ℤ and relate its expectation to the mechanism integral. L4679–4783 use the same masked distinguisher and mechanism for privacy, strict advantage above min(1/10, ε/(20√n)) and the four predictor bounds. The proof explicitly calls the specialization. The integer witness preserves the atom-sensitive threshold |R| − 1 (L4083, 4169ff.). The continuous and clipped constructions remain separate.

### P1.3 — Randomness, integer rule and call accounting

L1009–1057 compare twice the absolute integer gaps with 2J + 1 and prove the real-rule equivalence. L1062–1187 give invertible bit, conditional-mask, grid and product decodings. The domain has exactly 3s(n − 1) + clog₂(s) bits, separate from the oracle tapes. No rejection step is involved. At L1480–1496 the true, false and baseline queries use the overwritten vectors true, false and true, respectively. L1521 proves invariance of the whole returned pair for fixed coins and tapes, even for an arbitrary evaluator. This is extensional noninterference. L2255–2468 transport the uniform coins and independent finite tapes to the kernel model for each output bit. Abstention is the remaining mass. L2469–2492 apply this to the actual tape output. General kernels are analyzed directly, with no assertion that finite fair tapes implement irrational laws.

**Residual issue — executed calls.** L1499–1517 prove the length of a list generated separately from the answer functions. The proof uses only list lengths and arithmetic. The declared schedule agrees by inspection with the three families of evaluations today. But the output theorem observes only the first projection and the count theorem only the second. In a control I removed the oracle argument and every evaluation, kept the three lists, and returned none. Lean still proved the identical length bound and equality of the entire second projection with the original for arbitrary Unit-tape evaluators. The control does not satisfy the output theorem in general. It isolates what the instrumentation actually measures.

For a formal guarantee of exactly 3s abstract calls, define one batch of query records and run it through a traversal that charges one call and returns the answer for each record. Derive the result and count from this traversal, then transport the existing distribution proof. The smaller repair is to label L26, L1474–1521 and L2465–2468 as an exact query schedule and output-law proof, and drop the stronger execution wording. The bit-time exclusion is appropriate. Neither the masked sum at L4083 nor the two barrier attackers have formal running-time certificates.

### P1.4 — Fact 1.1 and the quarter-root calculation

**Closed within the stated component scope.** L2511–2530 integrate the DP inequality over sections of a measurable set against a common independent probability tape, charging δ once. L2536 and L2585 require positive n and normalized mechanisms. The randomized version requires obliviousness for each fixed tape and measurable prediction events on the product. This is the information-theoretic inequality in T138–145.

L2645–2791 use the inclusive Taylor sum with N = ⌈4x⌉ + 4. The proof bounds the remainder by 4/3 times the first omitted term and uses (0.68)^5 · 4/3 < 1/5. L2794–2832 construct the rounded L, E and natural k = AEL² and handle the small-exponential ceiling case separately. L2833–2906 prove ℓ + 1/2 < L, the two E bounds, 1 ≤ k ≤ exp(−ε)√n/5000 and k ≤ n under the explicit large-n inequality. The old real upper bound still admits L = 0. The new corollary prevents that degeneracy. These are mathematical definitions over reals, without an executable rational parameter algorithm or the eventual growth proof. L2909–2919 now admit γ = 1/(500k) while preserving a strict contradiction gap.

T296–311, 329–354 and 431–616 contain additional protocol and computational arguments. L27 explicitly excludes the computational ensemble, hybrid and collision analysis, Bob security and the AWEC-to-OT compiler. The component results do not prove an OT reduction.

### P1.5 and P2 — Scope, guards, exact moments and controls

- **Integer scope closed.** L29, L4832–4837 and L7177–7181 retain the natural floor and the quarter-root condition. Positivity of the logarithmic lower bound forces ℓ positive. The interval and dimension guards are explicit. The unused upper guard on η restricts the application to T637 as requested. The continuous-scale threshold and truncated realization at T756 are outside this certificate.
- **Conventions closed.** L135–139, L3017–3021 and L5578–5583 document totalization. L3199 guards the Fourier coefficient identity. L5606, L5638, L5727 and L5868 require nonempty slices. L5727 publicly states the centered second moment d(1 − W²/m²)(m − d)/(m − 1) for m ≥ 2. L5799–5863 handle m = 1 and d = 0 as well and reuse the equality at L5830.
- **Witnesses.** L7378–7463 compute the half flip gap for the all-positive input and masked test and specialize to n = 16 with error < 3/8 and hit > 3/8. L7469–7524 prove the two numerical premises at (4,1,1/4,28). The L7465–7468 comment goes too far in saying this witness itself applies the universal theorem to the all-revealed protocol. The statement ends at the two premises. Either shorten the comment or export the application. L7533–7537 check the illegal adaptive subset by kernel reduction. The slice is inhabited, as independently checked below.
- **Comment precision.** At L6715–6716 it is the reply *law* that is constant on a fiber. For randomized replies S and d become fixed after fixing the reply. The actual sum interchange at L7056–7116 respects this distinction. L7170's stronger accuracy wording is backed by the separate L5091 lemma.

## Independent declaration and hygiene checks

I appended a fresh command after L7641 in a temporary module with the target as an exact prefix. The command iterates `env.getLocalConstantInfos` with theorem subdeclarations included, resolves each name, records its kind and transitive `Lean.collectAxioms`, and compares the name sets in both directions against `env.constants.map₂`. Private names have a temporary module prefix. The comparison is within the same elaboration. I checked definition safety, opaque and axiom kinds, `ci.isUnsafe`, `Lean.isExtern` and `Lean.Compiler.getImplementedBy?`. The last original command is the gate at L7626–7641. No declarations follow it.

**690 distinct names, zero differences, zero disallowed dependencies.** There were 553 theorem entries, 133 safe definitions, one partial compiler companion, one inductive, one constructor and one recursor. Of the 690 names, 254 begin with `_private`. Zero unsafe entries, opaque entries, local axioms, extern implementations or implemented_by overrides were present.

| Transitive axiom set | Count |
|---|---:|
| Empty | 37 |
| propext | 119 |
| Classical.choice | 1 |
| propext, Quot.sound | 19 |
| propext, Classical.choice, Quot.sound | 514 |

For the temporary module named `PaperAudit`, the SHA-256 of the sorted UTF-8 declaration names with one LF per name is `a4ad75c2df58609174318e500cdc4b4c809de55b75557f13bef7442dd452ac47`. The module's first 7,641 lines hash to the target digest.

**Generated helper.** The one exception to a literal “no partial declarations” reading is `DPTheory.Papers.Paper02.bitsToFinEquiv._unsafe_rec`. The source at L1062 recurses structurally on k, and the public definition is safe. Lean generates the executable companion with `DefinitionSafety.partial`. See [Structural/Main.lean](/home/mfine/.elan/toolchains/leanprover--lean4---v4.37.0/src/lean/Lean/Elab/PreDefinition/Structural/Main.lean:201), [PreDefinition/Basic.lean](/home/mfine/.elan/toolchains/leanprover--lean4---v4.37.0/src/lean/Lean/Elab/PreDefinition/Basic.lean:285) and [Declaration.lean](/home/mfine/.elan/toolchains/leanprover--lean4---v4.37.0/src/lean/Lean/Declaration.lean:429) for the distinction between partial and unsafe. This is normal compiler machinery, with no user-written partial implementation or additional proof axiom. Source scanning found no proof holes, native decisions, user axioms, unsafe, partial, opaque, implemented_by or extern declarations. The negative control uses `decide +kernel`.

**Gate controls.** Three independent stdin controls with the same imports and gate each exited 1 for an unused private axiom, unsafe definition and private proof using sorry, respectively. A fourth control containing a hand-written partial loop and an opaque numeral passed the gate with three locals. The independent census classified two opaque declarations and one partial auxiliary. This is a gate coverage limitation. The gate checks unsafe status and the axiom allowlist. It does not enforce a ban on partial or opaque declarations. A future hygiene check could report these kinds and implementation attributes separately, distinguishing generated companions from source declarations.

## Adversarial probes

I compiled a temporary copy with the census appended, then imported the resulting module into a separate probe file. The corrected probe suite exited 0. Deliberately rejected gate controls were separate. These checks distinguish genuine counterexamples to a careless extension from cases the new theorems handle.

| Probe | Result |
|---|---|
| Round-1 scalar separation at η = 1/4 | The old implication still holds at p = q = 0 for every β while its conclusion is false. β = p = q = 1/2 is a positive control. The new theorem rules out simultaneous zero induced values at the witness parameters. |
| Universal application at n = 4, ε = 1, η = 1/4, ℓ = 28 | Derived 3/4 ≤ p + q for arbitrary Γ using only the two numerical premises from the witness, then instantiated an all-revealed protocol and an all-hidden protocol that flips every sign for z < 0 and samples a uniform reply otherwise. |
| Empty hidden set | With unit scales the point mass gives p = 0, q = 1. At e = 1001 the actual predictor returns zero. The unguarded formula would still have error 1001 > 1000. |
| Nontrivial large perturbations | At ε = 32, η = 1/4, m = 4, τ = 1. Two flips exceed the threshold. For the all-hidden flip-all protocol, proved β = 1 and p ≥ 7/8 for every positive scalar scale. This exercises the other end of the tradeoff. |
| Illegal adaptive subset | Exhibited a member of the (4,0) slice, independently reduced the all-positive-index subset test for every vector by kernel decision, and instantiated the public variance equality for fixed {0,1}. Adaptive squared deviation is 4 with size 2. A fixed pair has second moment 4/3. |
| Empty averages and kernel | Verified zero on Fin 0, the impossible (1,0) slice and the order-zero Fejér kernel. These remain raw conventions outside the guarded claims. |
| Infinite alphabet and stochastic kernel | Synthesized Infinite (Fin 1 → ℤ), instantiated the bundled Fejér theorem at n = ε = 1, and applied the general predictor to arbitrary μ on SignVec 2 × ℕ and arbitrary fixed PMF Bool. Checked the n = 16 witness type. |
| Non-dyadic grid and call schedule | At n = 2, s = 3, Lean verified M = 4 and 11 fair bits. Tested both orientations and a tie. The concrete execution with zero coins and a coordinate-reading evaluator logged nine calls, three each on (mask bit, replacement) = (true,true), (true,false), (false,true), with no read of the original target bit. Checked the tape-law specialization. The dummy control above reproduces the list with no oracle. |
| Fact 1.1 and arithmetic | Instantiated the randomized theorem on a constant probability mechanism with independent tape. Reproduced the old L = 0 and L = 1 examples, the latter at n = 10⁸, and applied the gap lemma at equality γ = 1/500 with k = 1. Applied the new integer constructor at A = η₁ = ℓ = 1, ε = 0, n = 2⁶⁴ to obtain 1 ≤ k ≤ n. This tests the parameter lemma, without identifying A = 1 with the paper's cryptographic constant. |
| Floor separation | Lean proved ⌊27.9⌋ = 27 < 4 log 1000 < 27.9. The source's real threshold alone still cannot justify the integer theorem. |

The decisive universal application, with the paper namespace open, is short enough to reproduce directly.

```lean
theorem actual (Γ : PerturbedRevealProtocol 4) :
    ∃ l : ℝ, ∃ h : 0 < l,
      3/4 ≤ protocolAliceAdv Γ 1 (1/4) l (by norm_num) h +
          protocolBobSuccess Γ 1 28 l (by norm_num) h := by
  have t := theorem3B_perturbed_reveal_barrier_universal (n := 4) (ε := 1) (η := 1/4)
    (ℓ := 28) (by decide) (by norm_num) (by norm_num) (by norm_num)
    witness_theorem3B_nontrivial.1 witness_theorem3B_nontrivial.2
  have b := (t.2.2.2.2 Γ).2.2.2
  rw [show (3:ℝ)/4 = 1 - 1/4 by norm_num]
  exact ⟨_, _, b⟩
```

For the trace control, copy L1486–1491's coin decoding, coordinate replacement and three list definitions into a function of s, i, z and coins alone. Return `(none, queriesT ++ queriesF ++ queriesS)`. The equality of second projections with the real execution is definitional (`rfl`). The length proof still closes by unfolding the control, simplifying with `List.length_append` and `List.length_ofFn`, and using `omega`. This is a specification test, with no evidence of a wrong answer or skipped evaluation in the current run.
