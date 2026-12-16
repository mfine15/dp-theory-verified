# Paper 7 independent Lean audit

**Verdict — MAJOR REVISION.** The principal defect is incomplete theorem coverage presented as full upper bounds. Theorem 2 lacks the probabilistic load and full space argument. Theorem D.2 proves privacy and utility given a hash family but lacks the small-seed construction and the space theorem. Theorem 3 has a different approximate mechanism and no formal bit bound. These are substantive gaps in a paper about space. I found no reason to reject the mathematics of the proved lower-bound reduction or the twin-block bound.

I use P0 for a trust failure, false result or vacuity invalidating a headline proof, P1 for missing material guarantees or a materially misleading scope claim, and P2 for precision or reuse issues. Line numbers below are one-based in `Paper07_StreamingPanDP.lean` and `sources/prob09_book.tex` in the audited checkout.

## Findings

**P0 — none identified.** In particular neither an arbitrary zero measure nor an external communication axiom is being passed off as a private algorithm.

### P1.1 — Theorem 2 has no end-to-end accuracy or space theorem

TeX 271–358 and 861–878, Lean 1908–2209. The one-pass fold, capped counts, all-stream user sensitivity, and pure DP of an input-independent mixture are genuine. The array cost at 1953 bounds only the counters. The distribution at 2067 is over whole functions, with no small seed or implementation cost. The exactness theorem at 2036 and tail at 2086 **assume** no bucket overflows. The latter is for one fixed hash and a natural threshold. No theorem chooses the cap and hash parameters, handles both cap regimes, proves a failure bound over the hash draw for each promised stream, or combines that bound with noise at the requested real Δ. The discrete noise is a legitimate variant requiring its own rounding analysis. In particular an integer tail estimate evaluated at floor Δ alone does not give the displayed real-threshold estimate.

A concrete stress test uses T=N=4096, ε=1, β=1/4, Δ=1200. The TeX threshold is about 830.22, C=577 and B=32. Give every user one true record and put all hash mass on the constant-zero function. The capped sum is 577. Success requires noise at least 2319, whose probability is at most exp(−2319/577) < 0.019 by the discrete geometric tail. This distribution satisfies the proved privacy theorem. It demonstrates why the no-overflow premise matters. The paper's proposed random polynomial is a different distribution and is not refuted by this example.

The median pair really uses two ε/2 mechanisms, negates payloads without changing IDs and breaks ties toward zero. At 2193 the rank implication assumes both estimates are already accurate. There is no 1−β rank guarantee or total space bound. To close this finding, instantiate a succinct family, prove the load event, budget noise including rounding, charge the seed plus counters, and derive both promised guarantees. Otherwise label these component lemmas only.

### P1.2 — Appendix D.3 lacks the space and existence result

TeX 1170–1221, Lean 5920–6144, 6985–7030, 7310–7323 and 8104–8123. Both final theorems take an explicit H. The structure called `PairwiseUniformHash` requires only finite seed, decidable equality, a PMF and pairwise collision upper bounds. This suffices for the proofs. It neither implies pairwise uniformity nor bounds the seed length. Even adding arbitrary independent unused seed bits preserves every premise, and the algorithm keeps that seed in both phases. A uniform random full table also works mathematically for every finite d, so H is consistent. Its dℓ bits do not deliver the claimed asymptotics. The affine finite-field construction with 2r seed bits is absent.

The state includes an unbounded natural clock and integer counters. These types admit infinitely many values. Clipping and a known horizon plausibly bound reachable values, but there is no reachable-state encoding, bound on its bit length, or derivation of the claimed d-independent sufficient n from the implicit conditions. Prove a small-seed instance and bound each reachable phase including clock, signature, candidate and seed. Supply the n estimate or scope it out. The unconditional language is justified only for the implications for every admissible H.

### P1.3 — Theorem 3 is a variant with incomplete resource and adjacency coverage

TeX 425–447, Lean 2232–2550, 2669–2844, 2882–3038. The hub and positive rays avoid duplicate zero states. The metric, update contraction, substitution bound 2, insertion/deletion bound 1 and majority invariant are substantive. The pure mechanism uses the intended ε/2 score and proves sharp ε privacy and the specified real margin. The approximate mechanism uses discrete Laplace at rate ε/2 and threshold 2+ceil(2 ln(2/δ)/ε). Its sufficient doubled excess is that threshold plus ceil(2 ln(1/β)/ε). TeX uses continuous noise and doubled excess 2+2 ln(1/(δβ))/ε. Domain independence survives, the exact guarantee changes.

Both mechanism privacy conclusions use substitution only. This covers the fixed-length reading of Theorem 3. It does not certify the full mixed adjacency of Definition 1.1 on variable lengths, even though deterministic sensitivity for both kinds is proved. No theorem charges ceil(log₂ d)+ceil(log₂(T+1)) bits. The mathematical counter is unbounded in the type. Prove the reachable encoding and specify the adjacency and margin variant precisely. The term “optimal-space” in the header goes beyond what is checked.

### P1.4 — The scope disclosure is incomplete and contains specific overclaims

Lean 16–100 has “Scope and Coverage” and no “Not Formalized” section. It explicitly flags the external Theorem 1 assumption, which is good. However, the Appendix A Task 2 claim at 55–56 includes M > T/(8g). Lean 1871 only proves the two rank implications given lengths, zero counts and margins. There is no Task 2 choice of M, g and L′, bound on M, or four-copy protocol (TeX 751–851). The earlier parameter lemma uses the different main-theorem parameters. Theorem 1 targets binary sum. The all-true and one-item identities at 629–639 do not themselves lift arbitrary singleton-domain algorithms to that theorem. The reduction can be specialized by weakening the utility premise to all-true streams and mapping the domain.

The “100% unconditional” labels and the Appendix C reference need a theorem-by-theorem coverage table. In particular the full Appendix A parameter extensions, Appendix B prime-field variant and barrier, full Appendix C regimes and baseline, Appendix D.1–D.2 and frontier discussion are outside the proved results. Their omission is acceptable if clearly scoped. Deferred Lake wiring for the 17-paper batch is intentional and carries no finding.

### P2 — Precision and safe reuse

* The generic pan predicates allow arbitrary measurable spaces. With both σ-algebras indiscrete even a machine returning its input bit can meet zero-budget privacy for measurable events. Require discrete observations when using these APIs for raw memory disclosure, or document the assumption. This does not affect the master theorem (discrete state, standard real output) or D.2 (explicit top spaces).
* The header lists names that do not resolve as written. Use `BMState.update_one_lipschitz`, `BMState.run_majority_invariant`, `twoArrayMedianMech_probPureDP`, and `twoPhaseAlg_panPrivate` / `twoPhaseAlg_utility`. The purported `twinBlock_state_dp` is a local `hM_dp` inside the master proof. The good-event failure lemma at 6793–6800 proves ≤ 3δ₀/2, while the header says strict <. The weak bound suffices. The public DISJ solver conclusion is ≤ 1/4.
* Name the hash interface for its collision property or state explicitly that only this consequence of pairwise independence is assumed. The finite seed PMF need not be uniform.

## Statement and proof checks

### Models and Lemma 1.3

TeX 103–146, Lean 117–615. Event substitution preserves length and agrees off one index. Allowing an out-of-range witness permits equality only. Event add/remove uses a shared prefix and suffix with exactly one insertion in either direction, plus equality. For nonnegative budgets these reflexive closures are harmless. User deletion filters every occurrence of one ID, preserving the order of survivors. The bounded subtype bounds both endpoints and the multi-user chain stays within T. `OnePerUser` checks distinct IDs, not distinct records. It appears on the utility side only.

The multipass machine has finite nonempty S, a PMF initializer, a pass-indexed local transition, and a final kernel seeing only S. Passes reuse the same stream and carry the previous state. No length, free user history or future record enters the kernel. Space is ceil(log₂ |S|). The main theorem requires R>0. The one-pass model drops finiteness. It samples a prefix state once and continues the suffix from that state, preserving dependence between state and output. Both pan predicates compare the same t including 0 and the endpoint, on valid streams. The fixed version uses Hamming distance ≤1. Marginals follow by projection. All these models are PMF-based, so even real-valued outputs have at most countable support. General nonatomic kernels from a literal arbitrary-kernel reading of the paper are outside the formalization.

`Defs.lean` 78, 217–248 separates the raw inequalities from probability and nonnegative budgets. All headline privacy predicates are guarded and all algorithm outputs are PMFs. On inhabited inputs mass zero cannot meet the univ condition. Finite probability prevents infinity collapsing to zero via `.toReal`. `Composition.lean` 254 and 303 supply the geometric iteration and closed form. Lean 571 and 601 prove both upper inequalities and the lower rearrangement in the correct direction for ε>0, also allowing a zero-step chain. No symmetry assumption or division by zero is needed.

### Theorem 1 and the external premise

TeX 157–255, Lean 661–763, 785–804, 908–1187, 1190–1863. The reduction and explicit constant pass review. The NO predicate is pairwise disjointness. YES requires a shared element and pairwise disjoint remainders. For L′≥5 this forces uniqueness. The actual parameter lemma proves L′≥5, M>T/(2g)>0, and g(M+L′)≤T. Hence both promises are inhabited (all empty versus all the same singleton), with no one-player degeneracy. For example T=N=100, ε=0.2, Δ=3, β=0.04, δ=0 gives g=1, L′=7, M=93. This checks the parameter range, without asserting a useful private estimator at that point.

Messages are finite, nonempty, scheduled in advance, and depend only on the transcript and the speaker's own set. `runPrefix` enforces that restriction. The decision kernel sees only the transcript. The cost sums ceiling logarithms. A singleton alphabet cannot signal a private bit. The simulator posts state and first-pass cumulative weight, with clipping inactive on promises. Its test is y≤gW−Δ−1. NO and the YES deletion base satisfy the utility promise. The original YES stream need not. The bounded g-deletion chain transfers the base event probability back to YES. The communication inequality and parameter bounds yield exactly the strict coefficient c₀ ln(5/4)/36 with the additive ceil(log₂(T+1)) term.

**External validity.** At 1810 the hypothesis is pointwise at the derived M,L′ and a supplied positive c₀. It is true for a sufficiently small universal c₀ and faithful for this reduction. It would be false for arbitrary large c₀. Lean proves an implication for any c₀ satisfying the premise. It neither supplies that constant nor proves uniformity across sizes. A statement quantifying one constant outside all admissible sizes would make the Ω interpretation explicit. The hypothesis mentions only DISJ protocols, with no privacy or streaming conclusion smuggled in.

I checked [Gronemeier, STACS 2009, §1 and Theorem 1.2](https://arxiv.org/pdf/0902.1609#page=2) and the [later formulation of the same promise and blackboard bound](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2021.37). Gronemeier states sufficiently small constant error. Here is the mathematical bridge to exactly this interface.

1. Encode each alphabet by fixed-width bits. A private-coin speaker can sample the prescribed finite conditional law. For strict finite unbiased-coin conventions, approximate the finitely many conditional PMFs to dyadic precision so that accumulated total variation over all rounds and decision is at most 1/16. This costs no communication. The error stays at most 5/16.
2. A player can sample the transcript-only decision and post its bit if a public answer is required. Every solver costs at least one bit, since zero bits give identical output laws on the two inhabited promises. The extra bit at most doubles cost.
3. Independent constant repetition and majority reduce 5/16 to the sufficiently small constant of Theorem 1.2. Absorb both constant factors into c₀. The fixed schedule and lack of persistent private memory only restrict the simulated class. This argument is external mathematics. No assumption that the paper's cited result literally uses Lean's interface is necessary.

### Theorem 4 and its corollaries

TeX 515–691, Lean 3501, 3708, 4181, 4287, 4319, 4795–5634 and 5640–5918. The matrix has 400d′ rows and requires at least 40d′ hits simultaneously for every sign pair. Squaring the threshold gives exactly the 1/4 factor, with equality of the pair harmless. The existence proof covers ternary differences by moments, a finite tail estimate and a union bound. There is no assumed matrix or decoder oracle.

The zero-count branch implements 0⁰=0. The fixed prefix has bmd′ events, one bit flip costs at most bm substitutions, and the length and frequency caps are enforced in the utility calls. Substitution-only privacy is sufficient for a lower bound. The discrete state assumption permits the randomized state post-processing. Neither a finite space bound nor an extra suffix utility hypothesis is required. The derived budgets satisfy exp(ε′)≤√2 and δ′<0.025. The decoder at 5260–5286 depends on the state, public parameters, matrix and fresh simulated suffix randomness. The hidden input is used to analyze its success. An odd repetition count chosen by a geometric tail replaces the paper's particular Hoeffding count. The double Markov and median argument gives 0.85 × 0.99 success within Hamming radius d′/16. The resulting average accuracy >0.788 contradicts the DP ceiling <0.597.

The strict master constant |2ᵖ−2| b mᵖ √d′ / 32 is exact. The local length condition 2bmd′≤T is sufficient and follows from the paper's global one. The utility promise only through frequency 2m makes the result stronger. The three corollaries give explicit floor-sensitive inequalities. F₀ takes b=min(K₀,⌊d/4⌋), m=1 and only needs T≥d. The superlinear wrapper takes b=1,m=K₀ and asks for accuracy on all streams, a stronger premise than bounded-frequency accuracy alone. The sharper promise follows directly from the master. For 1<p<2 the norm proof really clamps and applies the derivative factor p(2K₀ d^(1/p))^(p−1). The asymptotic simplifications and comparisons with standard DP remain mathematical interpretation.

### D.2 privacy and utility checks

The implementation matches the fixed-n substitution experiment. It clips both phase-one draws, increments the vector, erases it at the split, retains the hash and signature, increments only on a match, and uses fresh clipped output noise at 2τ. The path identity at 6405 requires uniqueness among matches and at least one occurrence before recording a candidate. The ideal coupling at 6455 includes both bounds on the noise magnitudes and both strict upper thresholds. It does not silently assume injectivity on the entire universe.

Lean 5962–5981 uses a natural ceiling inside base-2 clog, equivalent to the TeX ceiling for positive parameters. The reciprocal is bounded by min(δ,β)/(10(n+1)²). The union on a neighboring pair has at most n+1 items, yielding ≤δ/20=δ₀/2 at 6188. At 6280 the single-stream event only excludes a nonmajority item colliding with the majority. Its probability is <β/4 even when β≪δ. Both are proved from H. The phase-two contribution (1+exp ε)·3δ₀/2 + δ₀/2 fits δ for ε≤1. The proof splits the differing phase and intrusion time, including the boundary. Privacy is on all length-n inputs, independent of the majority promise. Utility uses exactly the two additional lower bounds on n, frequency ≥4n/5, and proves failure strictly below β. For a numerical consistency check, n=65536, ε=1, δ=1/4, β=1/8 gives ℓ=39, τ=5 and required lower bounds about 18304.52 and 61.06. A constant stream satisfies the majority premise.

## Trust base and reproducibility

I audited Lean 4.37.0, aarch64, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d. SHA-256 of the Lean input was `6ca038547555c9a56c117e7b03ab667ddc4051664fcb62cab625dd134465f2de` and of the TeX input `5b82998562a2c4b37b5bf9e3f922c150f557e34d31b65c252a7f357e47ce5fcd`.

The module imports the `DPTheory` umbrella. It uses the discrete PMF characterization from `Defs.lean`, projection, randomized post-processing and product composition from `Composition.lean`, and the discrete Laplace mechanism, weights, exact tails and Boltzmann distribution from `Mechanisms.lean`. The two-array privacy proof identifies its PMF law with the product before composing. The coordinate prediction argument is local. The umbrella also exposes `Information.lean`.

The last project command is the gate at 8642–8669. There is no trailing declaration. The source scan found no sorry, admit, native_decide, user axioms, unsafe, partial, opaque, implemented_by or extern declarations. The corresponding keyword hits are diagnostics inside the gate. There is no local syntax, elaborator, option override or earlier run_cmd. The built-in gate checks nonzero coverage rather than asserting the precise count, and exempts generated declarations by suffix. I therefore inspected the exceptions independently. This is a module elaboration and transitive axiom audit using the installed dependency artifacts, without a full Mathlib replay.

**Build passed.** From the project root, `lake env lean DPTheory/Papers/Paper07_StreamingPanDP.lean` exited 0 with 0 errors and 0 warnings, 32 axiom summaries and the 1,000-declaration gate result. The log is at `/tmp/p7astra-build.log`.

**Independent sweep passed.** I copied all 8,669 lines byte-for-byte to `/tmp/p7astra/Paper.lean` and appended a second command. It counted every current-module entry, including private and generated declarations, unioned the results of Lean.collectAxioms, and printed every flag without a suffix exception. The run exited 0. The output in `/tmp/p7astra/sweep.log` records 1,000 entries and exactly {propext, Classical.choice, Quot.sound}. There were four flags, all generated. For each of BMState and TwoPhaseState the ctorIdx declaration maps to its own ctorIdx._impl and that implementation is unsafe. No partial declarations, custom axioms, opaque declarations, externs, other implementations or other unsafe declarations appeared. No direct DPTheory constant from Information.lean appeared in the type/value dependency scan. This second check uses Lean's own axiom collector, not an independent kernel implementation.

The exact extra command follows for reproduction with `lake env lean -j3 -R /tmp/p7astra -o /tmp/p7astra/Paper.olean /tmp/p7astra/Paper.lean`.

```lean
open Lean Elab Command in
run_cmd do
  let e ← getEnv
  let mut n := 0
  let mut axs : Lean.NameSet := {}
  let mut deps : Lean.NameSet := {}
  for (nm, ci) in e.constants.map₂.toList do
    n := n + 1
    let a ← liftCoreM (Lean.collectAxioms nm)
    for x in a do axs := axs.insert x
    let ib := Lean.Compiler.getImplementedBy? e nm
    if ci.isUnsafe || ci.isPartial || ib.isSome || Lean.isExtern e nm || (match ci with | .axiomInfo _ | .opaqueInfo _ => true | _ => false) then
      logInfo m!"FLAG {nm} unsafe {ci.isUnsafe} partial {ci.isPartial} impl {ib} extern {Lean.isExtern e nm}"
    for x in ci.getUsedConstantsAsSet.toList do
      if (`DPTheory).isPrefixOf x && !(`DPTheory.Papers).isPrefixOf x then deps := deps.insert x
  logInfo m!"INDEPENDENT {n} AXIOMS {axs.toList} DIRECT {deps.toList}"
```

## Executed adversarial probes

The following complete scratch file at `/tmp/p7astra/Probes.lean` imported the compiled copy and exited 0 with no diagnostics. Reproduce after the sweep with `lake env bash -c 'LEAN_PATH="/tmp/p7astra:$LEAN_PATH" lean -j1 /tmp/p7astra/Probes.lean'`. No project Lean or build configuration file was edited.

* Zero mass passes raw ApproxDP and fails both guarded predicates.
* A one-bit substitution separates the event relations. Deleting two separated records of one user is a single bounded user step.
* Two distinct users and one constant hash already separate promised utility from no overflow.
* A point-mass seed encoding two items by all-true and all-false signatures meets the hash interface for every positive ℓ. The final example actually instantiates the D.2 privacy theorem with this seed, n=65536, ε=1, δ=1/4 and β=1/8.
* Both raw state spaces admit injections from ℕ. This leaves open a finite reachable encoding.
* A machine releasing a raw bit satisfies the generic fixed-length pan predicate under indiscrete observation spaces. Measurable events there cannot distinguish the two bits. The top-space D.2 theorem excludes this trick.

```lean
import Paper
open DPTheory DPTheory.Papers.Paper07 MeasureTheory ProbabilityTheory
open scoped ENNReal
example : ApproxDP (fun _ : Unit => (0 : Measure Bool)) (fun _ _ => True) 0 0 := by
  intro _ _ _ _ _
  simp
example : ¬ ProbApproxDP (fun _ : Unit => (0 : Measure Bool)) (fun _ _ => True) 0 0 := by
  intro h
  have hh := (h.1 ()).measure_univ
  simp at hh
example : ¬ ProbPureDP (fun _ : Unit => (0 : Measure Bool)) (fun _ _ => True) 0 := by
  intro h
  have hh := (h.1 ()).measure_univ
  simp at hh

example : EventSubstAdj [true] [false] ∧ ¬ EventAddRemoveAdj [true] [false] := by
  refine ⟨⟨rfl, 0, ?_⟩, ?_⟩
  · rintro (_|i) hi
    · contradiction
    · simp
  · rintro (he|⟨l,r,x,h,g⟩|⟨l,r,x,h,g⟩)
    · contradiction
    all_goals
      have hh := congrArg List.length h
      have gg := congrArg List.length g
      simp only [List.length_append, List.length_cons, List.length_nil] at hh gg
      omega

example : BoundedUserAdj 3
    (⟨[(true,true),(false,true),(true,false)], by decide⟩ : BoundedUserStream Bool Bool 3)
    ⟨[(false,true)], by decide⟩ := Or.inr (Or.inl ⟨true, rfl⟩)

def small : UserStream (Fin 2) Bool := [(0,true),(1,true)]
example : OnePerUser small ∧ binarySum small = 2 ∧
    bucketSum (C := 1) (fun _ : Fin 2 => (0 : Fin 4)) small = 1 := by
  unfold OnePerUser
  decide

noncomputable def deterministicHash (ℓ : ℕ) (hl : 1 ≤ ℓ) : PairwiseUniformHash 2 ℓ where
  Seed := Unit
  eval := fun _ u _ => decide (u = 0)
  seedPMF := PMF.pure ()
  collision_le := by
    intro u v huv
    have hg : (fun _ : Fin ℓ => decide (u = 0)) ≠ (fun _ => decide (v = 0)) := by
      intro h
      have hh := congrFun h ⟨0,hl⟩
      fin_cases u <;> fin_cases v <;> simp_all
    simp [hg]

example : Infinite (TwoPhaseState Unit 2 1) :=
  Infinite.of_injective (fun n : ℕ => TwoPhaseState.phase1 () n (fun _ => 0))
    (by intro n m h; injection h)
example : Infinite (BMState 2) :=
  Infinite.of_injective (fun n : ℕ => BMState.ray 0 n) (by intro n m h; injection h)

noncomputable def leak : OnePassStreamingAlg Bool Bool Bool where
  init := PMF.pure false
  step := fun _ x => PMF.pure x
  out := PMF.pure
example (b : Bool) : leak.eval [b] = PMF.pure b := by
  simp [OnePassStreamingAlg.eval, OnePassStreamingAlg.stateAfter, OnePassStreamingAlg.runFrom, leak]
example : let _ : MeasurableSpace Bool := ⊥
          PanPrivateFixed leak 1 0 0 := by
  intro inst t
  refine ⟨fun _ => inferInstance, le_rfl, le_rfl, ?_⟩
  intro x y _ s hs
  change MeasurableSet[MeasurableSpace.prod (⊥ : MeasurableSpace Bool) (⊥ : MeasurableSpace Bool)] s at hs
  have hb : MeasurableSpace.prod (⊥ : MeasurableSpace Bool) (⊥ : MeasurableSpace Bool) = ⊥ := by
    unfold MeasurableSpace.prod
    rw [MeasurableSpace.comap_bot, MeasurableSpace.comap_bot, sup_idem]
  rw [hb] at hs
  rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl <;> simp

example : ∃ H : PairwiseUniformHash 2 (twoPhase_ell 65536 (1/4) (1/8)),
    let _ : MeasurableSpace (TwoPhaseState H.Seed 2 (twoPhase_ell 65536 (1/4) (1/8))) := ⊤
    let _ : MeasurableSpace (Option (Fin 2)) := ⊤
    PanPrivateFixed (twoPhaseAlg (n := 65536) (ε := 1) (δ := 1/4) (β := 1/8)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) H)
      65536 1 (1/4) := by
  have he := (twoPhase_ell_bounds (n := 65536) (δ := 1/4) (β := 1/8) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  exact ⟨deterministicHash _ he, twoPhaseAlg_panPrivate (n := 65536) (ε := 1) (δ := 1/4)
    (β := 1/8) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (deterministicHash _ he)⟩
```
