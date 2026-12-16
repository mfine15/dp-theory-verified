# HG05 Astra · Round 1 adversarial Lean 4 audit

**ACCEPT (BREAKTHROUGH MACHINE-VERIFIED IN LEAN 4)**

**P0 0 · P1 0 · P2 1.** The accepted result is the information-theoretic, fixed-position, event-level approximate-DP **upper bound** in [HG05_TurnstileQuarterPower.lean](HG05_TurnstileQuarterPower.lean). It covers arbitrary names, both signed-count conventions and all timestamps together. The theorem has **no external mathematical `Prop` premise**. Its seven inequality hypotheses give the parameter domain. The only other requirement on names is decidable equality.

The strongest attempted counterexample succeeded at the small witness and failed against the uniform theorem. Lean proves an always-zero output satisfies the entire specification at the Section 7 parameters. Lean also proves that at \(T=2^{128},\varepsilon=1,\delta=1/2,\beta=1/10\), **every input-independent probability law fails** on at least one of two strict streams. That second result uses the actual formalized rate.

The verdict concerns the claimed exponent in [SOLUTION.md](../../../dp-holy-grails/hg-05/astra/SOLUTION.md) §§1–6. The target does not certify publication priority, the lower bound in §6, the adaptive-supplier extension in §5, or the continuous-noise constants in (1). These are outside the audited upper-bound statement. No claim of an efficient executable sampler follows.

## Finding register

**P2-01 · Section 7 overstates what the tiny witness excludes (7752–7770, 7914–7930).** The introductory claim about ruling out trivial mechanisms is too broad. On `Unit` the true answer never exceeds one. At the witness parameters the clipped error is exactly two. A Dirac mass on the all-zero sequence is normalized, causal, private under both adjacencies, and always accurate within this tolerance. The probe `smallPass` proves the conjunction and `privateZeros` supplies normalization. This is a limitation of the diagnostic. The theorem quantifies over every admissible horizon and universe, so the large-horizon refutation below resolves the vacuity concern. Describe the tiny case as a normalization and instantiation check, and add the large-horizon separation as a regression test.

## Integrity and independent audit

| Check | Result |
|---|---|
| Target SHA-256 before | `611563870a157d4ee6a5d3bf4301a242aaa9e8cb1fa6969bc0af465d35740501` |
| Target SHA-256 after | `611563870a157d4ee6a5d3bf4301a242aaa9e8cb1fa6969bc0af465d35740501` |
| Lean | 4.37.0, aarch64 Linux, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` |
| Requested source compile | Exit 0, 0 errors, 0 warnings, 28 axiom prints and one gate message |
| Independent module sweep | Exit 0, 968 distinct local constants, 0 disallowed dependencies |
| Final adversarial probe file | Exit 0, 0 errors, 0 warnings |

Ran the following from the supplied project. No `leanchecker` invocation. The target, project configuration, core and paper were left untouched.

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp
lake env lean DPTheory/Papers/HG05_TurnstileQuarterPower.lean
```

I compiled a byte-identical copy under the same module name in `/tmp/hg05r1`, using the project dependencies. The separate [sweep](/tmp/hg05_sweep.lean) used `import all` and selected constants by their originating module index from the completed environment. This includes private and generated declarations and avoids relying on the target's namespace, print list, gate counter or snapshot. For each constant I queried Lean's transitive `collectAxioms`, checked its kind and external status, enumerated implementation mappings and inspected type and value dependencies. The exact union was `{propext, Classical.choice, Quot.sound}`. There was no `sorryAx`, custom axiom, opaque or extern declaration. The sweep relies on Lean's axiom infrastructure and imported artifacts, not an independent kernel implementation.

The only source gate starts at 7966. Its final log at 8029 is the last line of the file. No trailing declarations or commands. The completed module count agrees with the in-file count. The only implementation mappings and exceptional bodies were as follows.

| Local helper (under `DPTheory.HG05`) | Inspection |
|---|---|
| `TurnstileEvent.ctorIdx._impl` | Unsafe, axiom set empty. The inductive's `ctorIdx` maps to this exact helper. Body reads `getObjTagNat x`. |
| `PresenceMode.ctorIdx._impl` | Same check for the other inductive. Empty axiom set and the same tag read. |
| `dyadicDecompAux._unsafe_rec` | Partial compiler version of the safe recursive definition at 5083. Identical type and universe parameters, only `propext`. Both branches recurse on the predecessor of the scale, the zero case returns the empty list. |

The only local type or body reference to any of the three helpers was the recursive helper's self-call. The two tag mappings are compiler metadata. No proof uses an unsafe body as a logical premise. Appendix B preserves the actual output.

## Statement-only audit

I read the elaborated types and unfolded predicates before crediting their names or the surrounding prose. Appendix A prints the statements and dependencies. Appendix C includes the full `pp.all` output, including inferred instances and binder types.

### Stream, counts and neighbors

| Source | What the definition forces |
|---|---|
| 85–101, `TurnstileEvent`, `TurnstileStream`, `PresenceMode` | An arbitrary `Type u`, a function on all of `Fin T`, and exactly insert, delete or no-op. No finite enumeration, prior bound on names, nonemptiness or legality restriction. A mode is fixed before choosing the mechanism. |
| 103–114, `item?`, `deltaEvent` | A non-noop carries its actual name. The matching item receives integer +1 or −1. Other coordinates and no-ops receive zero. Repeated names, deletions at zero and negative prefixes are legal. |
| 134–141, 165–173 | `presenceInt` uses strict positivity or inequality to zero, respectively. Both vanish at zero. `prefixCount` sums signed deltas over exactly indices below the prefix length. Activity counts touches regardless of sign and does not replace multiplicity in the answer. |
| 266–338 | `activeUniverse` is the finite union of touched singletons across the entire stream. This apparent future dependence cannot change the statistic. Any name absent up to the query contributes zero even if touched later. Repetitions collapse in the finset. `distinctCountInt` sums one indicator per item and `distinctCount` casts the integer exactly to a real. |
| 381–383 | `IsStrictTurnstile` asks for every item and every natural prefix length. Beyond T the sum is constant. This is exactly nonnegative multiplicity at every prefix. On such streams the two predicates agree. |
| 385–431 and [Defs.lean](../Defs.lean) | Replacement unfolds through `HammingAdj`, `HammingDist`, `hammingDist` to cardinality at most one of the unequal times. The local iff lemma independently exposes equality or agreement off one index. An edit may change name and sign simultaneously. Add/remove allows equality or agreement elsewhere with a no-op on either side. Both are symmetric and include the diagonal. Neither shifts the suffix, exactly as required by §1. |

Every output index `t : Fin T` is checked against prefix length `t.val + 1`. Index zero includes the first update and the last index includes the last. No dummy initial query replaces a required answer.

### Causality, privacy and accuracy

* **Online (493–510).** `prefixProj k hk` takes coordinates 0 through k−1 in order. It is measurable by coordinate projection. For every k ≤ T and every pair of inputs agreeing below k, `IsOnline` equates the two pushforward measures on the whole vector of k releases. Even future information hidden only in correlations would violate this equality. The codomain uses the ordinary product of real measurable spaces. There is no nonmeasurable-map escape. This is distributional causality. It makes no trace-level assertion about memory accesses or shared random seeds.
* **Probability and full privacy ([Defs.lean](../Defs.lean) 217, 228, 247).** The first conjunct gives `IsProbabilityMeasure (M x)` for every input, followed by nonnegative budgets. `ApproxDP` quantifies over all ordered adjacent pairs. `EpsDeltaClose` quantifies over every measurable set S and gives \(M(x)(S)\le e^\varepsilon M(y)(S)+\delta\) in extended nonnegative reals. The positive budgets make the real conversions exact. Symmetry gives both directions. The elaborated output is `Measure (Fin T → ℝ)` with `MeasurableSpace.pi` over `Real.measurableSpace`. This includes arbitrary Borel joint events, with no restriction to marginals, selected times or likely histories.
* **Quantifier order (7162–7172).** For each U, T, ε, δ, β and mode there is one M satisfying online, replacement privacy, add/remove privacy and accuracy for every input. M cannot be chosen per input, per neighboring pair or per timestamp. The seven proof arguments are exactly \(1\le T,0<\varepsilon,\varepsilon\le1,0<\delta,\delta\le1/2,0<\beta,\beta<1\). `DecidableEq U` supplies equality decisions, available classically for arbitrary types. No fixed-slot boundedness, concentration, cap, martingale, sensitivity or good-noise certificate is demanded from the caller.
* **Simultaneous success.** Inside a single measure application the bad event is existence of a time with strict error greater than E. It is a finite union of measurable coordinate tests. Taking its complement under the normalized law proves \(\Pr[\forall t, |Y_t-D_{t+1}|\le E]\ge1-\beta\) in zero-based notation. Equality at E succeeds. The scratch theorem `general` checks the complement conversion in Lean. Accuracy is uniform over fixed inputs, with a separate random experiment for each input.
* **Strict specialization (7726–7749).** Strictness appears solely inside the accuracy conclusion. Both privacy relations still cover unrestricted inputs. The proof discards the strictness premise because the threshold theorem already works on all streams, then uses monotonicity of the bad event under the larger explicit rate.

### Attempted rate attacks

Let \(D=1+\lceil\log_2 T\rceil, H=\lceil\log_2(2T+1)\rceil, B=2H, L=\log(2TD/\beta), s=\log(1/\delta)\). These follow by unfolding `treeDepth`, `embedDim`, `embedB` (2795–2801) and `calL` (6250). The formal rate at 7496 is the explicit inequality

\[
 E\le 4000 D^{3/2} B (L+1)s\,T^{1/4}/\varepsilon^{3/4}.
\]

The powers elaborate as real powers with real division. The proof checks \((T^{1/4}/\varepsilon^{3/4})^4=T/\varepsilon^3\). There is no integer truncation. All remaining factors are logarithmic or products of powers of logarithms. For example \(D,B=O(1+\log T)\) and \(L=O(1+\log T+\log(1/\beta))\). No universe, data, free constant or extra privacy power occurs. This is a finite inequality from which the tilde notation follows directly.

Unfolding 6242–6305 gives \(w=\lceil\sqrt{T\varepsilon}\rceil,n=\lfloor T/w\rfloor,M=\lceil n\varepsilon\rceil+1,K=D(8M+2(w+1)),a=2s/\varepsilon,\lambda=\min(1/(16a),\sqrt{\varepsilon/(128aK)}),A=B\sqrt{n/\varepsilon}\). The theorem controls the same `arbErrorBound` used inside the probability event. It equals

\[
 \min\{T,D[A+(16B+4)L/\lambda+5]\}.
\]

The paper's continuous version has no +5. Lean adds one to each tail cutoff and one further unit inside twice the learner margin for flooring. Integer sensitivity is preserved by `abs_floor_sub_floor_le` (1758). Thus the unclipped bound grows by exactly 5D and the clipped bound by at most 5D. This documented discrete variant preserves the claimed order.

Clipping is justified by both the truth and the decoded answer lying in [0,T]. When \(T\varepsilon<1\), the fourth-root expression already dominates T. For \(T\varepsilon\ge1\), the proof bounds the learner and tree terms, including \(1/\varepsilon\), by the displayed rate. Combining the two bounds gives the advertised clipped order. Taking δ or β exponentially tiny can make the logs large. The claim is explicit in those parameters.

## Proof-path cross-check against the paper

1. **Witness and online order.** The existential proof actually selects `arbMech` (6865, 7200s), a measurable pushforward of an adaptive PMF over two blocks of TD optional integers. The decoder at 6850 uses completed light nodes and the current learner emissions, then clips. The internal order puts the whole light block first. `adaptivePMF_concat_prod` (6739) factors this law, and `arbMech_isOnline` (6885) factors each k-output prefix through kD entries of each block. Hence internal ordering does not expose future answers.
2. **Privacy on bad paths.** `oneAtom_step_mgf_le_one` (1998), `adaptivePMF_mgf_le_one` (2552) and `adaptivePMF_epsDeltaClose` (2693) handle the null atom and convert the moment estimate to an event inequality. The last lemma requires conditional ratio bounds or equality and a charge cap on every positive-mass transcript. Impossible transcripts need no charge guarantee. The application at 6978–7157 discharges these conditions using slot matching (5727), at most two affected paired slots, at most four changed jump times, and budgets \(8MD\) and \(2(w+1)D\). The proof does not condition privacy on accuracy. The permutation and marks can use the fixed input pair in the analysis. This does not prove a separate adaptive-supplier theorem.
3. **Accuracy.** The projection and block potential invariant (3574) feed the learner accuracy result (3796). The light/heavy identity (4936) restores the actual statistic. The headline proof bounds the bad-event preimage, including clipping, then applies `adaptivePMF_union_bound` at 7478 to the combined steps at failure cost \(\beta/(2TD)\) each. There is no additional factor of T missing from success.

## Adversarial Lean results

The final [probe file](/tmp/hg05_audit_probes.lean) is preserved in Appendix D. All five named probe axiom prints contain only the allowed three axioms.

| Attack or instantiation | Lean result |
|---|---|
| Infinite universe, arbitrary legal horizon and budgets | `general` calls the headline theorem directly on ℕ for either mode. `strict` calls the strict corollary directly on ℕ and supplies a proof of strictness for inserting a new name at every step. Both were also specialized at T=4, ε=1/2, δ=1/100, β=1/10. |
| Negative counts and cancellation | Delete 17, insert 42, no-op, insert 17. Kernel evaluation gives threshold 1 and nonzero 2 after step two, then nonzero 1 after step four. Changing the first update to insert 99 passes replacement. Changing it to no-op passes add/remove. |
| Zero measure | Full specification contradicted at ℕ, T=4 by failure of probability mass. |
| Exact deterministic release | Full specification contradicted on Unit at T=1 by add/remove privacy. |
| Future answer broadcast at time zero | Full specification contradicted on Unit at T=2 by joint-prefix causality. |
| Normalized all-zero output | `smallPass` proves success at the Section 7 parameters. `largeReject` disproves it at T=2¹²⁸, ε=1, δ=β=1/2 on ℕ. The true final count is T. |
| Arbitrary input-independent randomized transcript | `inputIndependentImpossible` takes any normalized law at T=2¹²⁸, ε=1, δ=1/2, β=1/10. The formal rate gives E < T/2. All-no-op and fresh-name streams have final truths 0 and T. Their failure events cover the whole output space, so their probabilities cannot both be ≤ 1/10. This argument is symbolic and generates no giant stream. |

**Section 7, all six declarations checked.** The zero-measure theorem (7774) needs a nonempty input domain, supplied even by the all-no-op stream. The deterministic theorem (7785) separates no-op from insertion for both modes and both relations at every δ < 1. The clairvoyance theorem (7827) compares equal first inputs and different second inputs via a singleton first-output event. The readout witness (7873) verifies both modes at 0, 1 and −1. The projection witness (7895) shows a doubled unit vector leaves the ball while projection restores the norm bound. It establishes this example, not uniqueness of projection. The end-to-end witness (7914) verifies unit mass, online behavior, both privacy claims and simultaneous accuracy, subject to P2-01. All six appear in the source compile axiom output and the independent traversal.

## Appendix A · Statements and unfolded dependencies

Verbatim Lean output from the imported module. The first eight declarations use `#print`. The final three use `#check @name` to print the types without proof terms. Appendix C exposes every inferred argument.

```text
inductive DPTheory.HG05.TurnstileEvent.{u_1} : Type u_1 → Type u_1
number of parameters: 1
constructors:
DPTheory.HG05.TurnstileEvent.insert : {U : Type u_1} → U → TurnstileEvent U
DPTheory.HG05.TurnstileEvent.delete : {U : Type u_1} → U → TurnstileEvent U
DPTheory.HG05.TurnstileEvent.noop : {U : Type u_1} → TurnstileEvent U
@[reducible] def DPTheory.HG05.TurnstileStream.{u_1} : Type u_1 → ℕ → Type u_1 :=
fun (U : Type u_1) (T : ℕ) => Fin T → TurnstileEvent U
inductive DPTheory.HG05.PresenceMode : Type
number of parameters: 0
constructors:
DPTheory.HG05.PresenceMode.threshold : PresenceMode
DPTheory.HG05.PresenceMode.nonzero : PresenceMode
def DPTheory.HG05.distinctCount.{u_1} : {U : Type u_1} →
  [DecidableEq U] → {T : ℕ} → PresenceMode → TurnstileStream U T → ℕ → ℝ :=
fun {U : Type u_1} [DecidableEq U] {T : ℕ} (mode : PresenceMode) (x : TurnstileStream U T) (t : ℕ) =>
  ↑(distinctCountInt mode x t)
def DPTheory.HG05.IsStrictTurnstile.{u_1} : {U : Type u_1} → [DecidableEq U] → {T : ℕ} → TurnstileStream U T → Prop :=
fun {U : Type u_1} [DecidableEq U] {T : ℕ} (x : TurnstileStream U T) => ∀ (t : ℕ) (u : U), 0 ≤ prefixCount x t u
@[reducible] def DPTheory.HG05.EventReplaceAdj.{u_1} : {U : Type u_1} →
  [DecidableEq U] → {T : ℕ} → TurnstileStream U T → TurnstileStream U T → Prop :=
fun {U : Type u_1} [DecidableEq U] {T : ℕ} (x y : TurnstileStream U T) => DPTheory.HammingAdj x y
def DPTheory.HG05.EventAddRemoveAdj.{u_1} : {U : Type u_1} →
  {T : ℕ} → TurnstileStream U T → TurnstileStream U T → Prop :=
fun {U : Type u_1} {T : ℕ} (x y : TurnstileStream U T) =>
  x = y ∨
    ∃ (tStar : Fin T),
      (∀ (t : Fin T), t ≠ tStar → x t = y t) ∧ (x tStar = TurnstileEvent.noop ∨ y tStar = TurnstileEvent.noop)
def DPTheory.HG05.IsOnline.{u_1} : {X : Type u_1} →
  {T : ℕ} → ((Fin T → X) → MeasureTheory.Measure (Fin T → ℝ)) → Prop :=
fun {X : Type u_1} {T : ℕ} (M : (Fin T → X) → MeasureTheory.Measure (Fin T → ℝ)) =>
  ∀ (k : ℕ) (hk : k ≤ T) (x y : Fin T → X),
    (∀ (s : Fin T), ↑s < k → x s = y s) →
      MeasureTheory.Measure.map (prefixProj k hk) (M x) = MeasureTheory.Measure.map (prefixProj k hk) (M y)
@arbitraryUniverse_quarterPower_theorem : ∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ},
  1 ≤ T →
    ∀ {ε δ β : ℝ},
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ ≤ 1 / 2 →
              0 < β →
                β < 1 →
                  ∀ (mode : PresenceMode),
                    ∃ (M_mech : TurnstileStream U T → MeasureTheory.Measure (Fin T → ℝ)),
                      IsOnline M_mech ∧
                        DPTheory.ProbApproxDP M_mech EventReplaceAdj ε δ ∧
                          DPTheory.ProbApproxDP M_mech EventAddRemoveAdj ε δ ∧
                            ∀ (x : TurnstileStream U T),
                              (M_mech x)
                                  {y : Fin T → ℝ |
                                    ∃ (t : Fin T), arbErrorBound T ε δ β < |y t - distinctCount mode x (↑t + 1)|} ≤
                                ENNReal.ofReal β
@arbErrorBound_quarterPower_rate : ∀ {T : ℕ},
  1 ≤ T →
    ∀ {ε δ β : ℝ},
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ ≤ 1 / 2 →
              0 < β →
                β < 1 →
                  arbErrorBound T ε δ β ≤
                    4000 * ↑(treeDepth T) * √↑(treeDepth T) * ↑(embedB T) * (calL T β + 1) * Real.log (1 / δ) *
                      (↑T ^ (1 / 4) / ε ^ (3 / 4))
@strictTurnstile_quarterPower_corollary : ∀ {U : Type u_1} [inst : DecidableEq U] {T : ℕ},
  1 ≤ T →
    ∀ {ε δ β : ℝ},
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ ≤ 1 / 2 →
              0 < β →
                β < 1 →
                  ∃ (M_mech : TurnstileStream U T → MeasureTheory.Measure (Fin T → ℝ)),
                    IsOnline M_mech ∧
                      DPTheory.ProbApproxDP M_mech EventReplaceAdj ε δ ∧
                        DPTheory.ProbApproxDP M_mech EventAddRemoveAdj ε δ ∧
                          ∀ (x : TurnstileStream U T),
                            IsStrictTurnstile x →
                              (M_mech x)
                                  {y : Fin T → ℝ |
                                    ∃ (t : Fin T),
                                      4000 * ↑(treeDepth T) * √↑(treeDepth T) * ↑(embedB T) * (calL T β + 1) *
                                            Real.log (1 / δ) *
                                          (↑T ^ (1 / 4) / ε ^ (3 / 4)) <
                                        |y t - distinctCount PresenceMode.threshold x (↑t + 1)|} ≤
                                ENNReal.ofReal β
```

<details>
<summary>Supporting definitions from the same environment</summary>

```text
def DPTheory.HammingAdj.{u_1} : {n : ℕ} → {X : Type u_1} → [DecidableEq X] → (Fin n → X) → (Fin n → X) → Prop :=
fun {n : ℕ} {X : Type u_1} [DecidableEq X] (x y : Fin n → X) => DPTheory.HammingDist x y ≤ 1
def DPTheory.HammingDist.{u_1} : {n : ℕ} → {X : Type u_1} → [DecidableEq X] → (Fin n → X) → (Fin n → X) → ℕ :=
fun {n : ℕ} {X : Type u_1} [DecidableEq X] (x y : Fin n → X) => hammingDist x y
def hammingDist.{u_2, u_3} : {ι : Type u_2} →
  {β : ι → Type u_3} → [Fintype ι] → [(i : ι) → DecidableEq (β i)] → ((i : ι) → β i) → ((i : ι) → β i) → ℕ :=
fun {ι : Type u_2} {β : ι → Type u_3} [Fintype ι] [(i : ι) → DecidableEq (β i)] (x y : (i : ι) → β i) =>
  {i : ι | x i ≠ y i}.card
def DPTheory.ProbApproxDP.{u_1, u_2} : {α : Type u_1} →
  {β : Type u_2} → [inst : MeasurableSpace β] → (α → MeasureTheory.Measure β) → (α → α → Prop) → ℝ → ℝ → Prop :=
fun {α : Type u_1} {β : Type u_2} [MeasurableSpace β] (M : α → MeasureTheory.Measure β) (Adj : α → α → Prop)
    (ε δ : ℝ) =>
  (∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)) ∧ 0 ≤ ε ∧ 0 ≤ δ ∧ DPTheory.ApproxDP M Adj ε δ
def DPTheory.ApproxDP.{u_1, u_2} : {α : Type u_1} →
  {β : Type u_2} → [inst : MeasurableSpace β] → (α → MeasureTheory.Measure β) → (α → α → Prop) → ℝ → ℝ → Prop :=
fun {α : Type u_1} {β : Type u_2} [MeasurableSpace β] (M : α → MeasureTheory.Measure β) (Adj : α → α → Prop)
    (ε δ : ℝ) =>
  ∀ (x y : α), Adj x y → DPTheory.EpsDeltaClose (M x) (M y) ε δ
def DPTheory.EpsDeltaClose.{u_2} : {β : Type u_2} →
  [inst : MeasurableSpace β] → MeasureTheory.Measure β → MeasureTheory.Measure β → ℝ → ℝ → Prop :=
fun {β : Type u_2} [MeasurableSpace β] (μ ν : MeasureTheory.Measure β) (ε δ : ℝ) =>
  ∀ (s : Set β), MeasurableSet s → μ s ≤ ENNReal.ofReal (Real.exp ε) * ν s + ENNReal.ofReal δ
def DPTheory.HG05.prefixProj : {T : ℕ} → (k : ℕ) → k ≤ T → (Fin T → ℝ) → Fin k → ℝ :=
fun {T : ℕ} (k : ℕ) (hk : k ≤ T) (f : Fin T → ℝ) (i : Fin k) => f ⟨↑i, prefixProj._proof_1 k hk i⟩
def DPTheory.HG05.activeUniverse.{u_1} : {U : Type u_1} → [DecidableEq U] → {T : ℕ} → TurnstileStream U T → Finset U :=
fun {U : Type u_1} [DecidableEq U] {T : ℕ} (x : TurnstileStream U T) =>
  Finset.univ.biUnion fun (s : Fin T) =>
    match (x s).item? with
    | some u => {u}
    | none => ∅
def DPTheory.HG05.distinctCountInt.{u_1} : {U : Type u_1} →
  [DecidableEq U] → {T : ℕ} → PresenceMode → TurnstileStream U T → ℕ → ℤ :=
fun {U : Type u_1} [DecidableEq U] {T : ℕ} (mode : PresenceMode) (x : TurnstileStream U T) (t : ℕ) =>
  ∑ u ∈ activeUniverse x, presenceInt mode (prefixCount x t u)
def DPTheory.HG05.presenceInt : PresenceMode → ℤ → ℤ :=
fun (mode : PresenceMode) (c : ℤ) =>
  match mode with
  | PresenceMode.threshold => if 0 < c then 1 else 0
  | PresenceMode.nonzero => if c ≠ 0 then 1 else 0
def DPTheory.HG05.prefixCount.{u_1} : {U : Type u_1} → [DecidableEq U] → {T : ℕ} → TurnstileStream U T → ℕ → U → ℤ :=
fun {U : Type u_1} [DecidableEq U] {T : ℕ} (x : TurnstileStream U T) (t : ℕ) (u : U) =>
  ∑ s : Fin T, if ↑s < t then deltaEvent u (x s) else 0
def DPTheory.HG05.deltaEvent.{u_1} : {U : Type u_1} → [DecidableEq U] → U → TurnstileEvent U → ℤ :=
fun {U : Type u_1} [DecidableEq U] (u : U) (x : TurnstileEvent U) =>
  match x with
  | TurnstileEvent.insert v => if v = u then 1 else 0
  | TurnstileEvent.delete v => if v = u then -1 else 0
  | TurnstileEvent.noop => 0
def DPTheory.HG05.arbErrorBound : ℕ → ℝ → ℝ → ℝ → ℝ :=
fun (T : ℕ) (ε δ β : ℝ) =>
  min (↑T)
    (↑(treeDepth T) *
      (fixedA T (arbN T ε) ε + 2 * (calH T (calLam ε δ (arbK T ε)) β + 1) + calH0 T (calLam ε δ (arbK T ε)) β))
def DPTheory.HG05.treeDepth : ℕ → ℕ :=
fun (T : ℕ) => Nat.clog 2 T + 1
def DPTheory.HG05.embedDim : ℕ → ℕ :=
fun (T : ℕ) => Nat.clog 2 (2 * T + 1)
def DPTheory.HG05.embedB : ℕ → ℕ :=
fun (T : ℕ) => 2 * embedDim T
def DPTheory.HG05.calL : ℕ → ℝ → ℝ :=
fun (T : ℕ) (β : ℝ) => Real.log (2 * ↑T * ↑(treeDepth T) / β)
```

</details>

## Appendix B · Completed-module inspection

```text
special DPTheory.HG05.dyadicDecompAux._unsafe_rec unsafe=false partial=true axioms=[propext] type=ℕ →
  ℕ → ℕ → List (ℕ × ℕ) body=fun target x x_1 =>
  match x, x_1 with
  | 0, x => []
  | m.succ, pos =>
    if pos + 2 ^ m ≤ target then (pos + 2 ^ m, m) :: DPTheory.HG05.dyadicDecompAux._unsafe_rec target m (pos + 2 ^ m)
    else DPTheory.HG05.dyadicDecompAux._unsafe_rec target m pos
parent DPTheory.HG05.dyadicDecompAux unsafe=false partial=false typeEq=true levelEq=true recursive=true
implementation DPTheory.HG05.TurnstileEvent.ctorIdx => DPTheory.HG05.TurnstileEvent.ctorIdx._impl
special DPTheory.HG05.TurnstileEvent.ctorIdx._impl unsafe=true partial=false axioms=[] type={U : Type u_1} →
  DPTheory.HG05.TurnstileEvent U → ℕ body=fun {U} x => getObjTagNat x
implementation DPTheory.HG05.PresenceMode.ctorIdx => DPTheory.HG05.PresenceMode.ctorIdx._impl
special DPTheory.HG05.PresenceMode.ctorIdx._impl unsafe=true partial=false axioms=[] type=DPTheory.HG05.PresenceMode →
  ℕ body=fun x => getObjTagNat x
reference DPTheory.HG05.dyadicDecompAux._unsafe_rec -> DPTheory.HG05.dyadicDecompAux._unsafe_rec
checked 968 union [Quot.sound,
 Classical.choice,
 propext] exceptions [DPTheory.HG05.PresenceMode.ctorIdx._impl,
 DPTheory.HG05.dyadicDecompAux._unsafe_rec,
 DPTheory.HG05.TurnstileEvent.ctorIdx._impl]
```

<details>
<summary>Original source compile output</summary>

```text
'DPTheory.HG05.shiftOp_embedVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.ip_readoutVec_embedVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.hNorm_readoutVec_le_sqrt_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.projBall_step_nonexpansive' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.projBall_progress_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.oneAtom_step_mgf_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.adaptivePMF_mgf_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.adaptivePMF_epsDeltaClose' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.abs_levelDiscrepancy_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.learner_potential_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.learner_good_noise_accuracy' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.fixedLearnerTranscript_probApproxDP' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.fixedLearnerMech_isOnline' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.light_add_heavy_eq_distinctCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.exists_slot_perm_matching' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.fixedUniverse_main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.fixedErrorBound_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.arbMech_isOnline' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.arbTranscript_probApproxDP' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.arbitraryUniverse_quarterPower_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.arbErrorBound_quarterPower_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.strictTurnstile_quarterPower_corollary' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.zero_measure_not_probApproxDP' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.deterministic_distinctCount_not_probApproxDP' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.clairvoyant_not_isOnline' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.embedVec_nonvacuity_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.projBall_needed_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'DPTheory.HG05.nonvacuity_arbitraryUniverse_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
HG05_TurnstileQuarterPower automated axiom gate PASSED: 968 declarations axiom-checked (2 compiler-generated ctorIdx._impl unsafe helpers and 1 compiler-generated _unsafe_rec partial helper verified and still axiom-checked); 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ {propext, Classical.choice, Quot.sound}.
```

</details>

## Appendix C · Exact fully explicit types

The following is the second print pass with `pp.all` enabled. No docstrings, source comments or proof bodies of the three theorems are included.

<details>
<summary>Raw Lean output for all eleven requested declarations</summary>

```text
inductive DPTheory.HG05.TurnstileEvent.{u_1} : (U : Type u_1) → Type u_1
number of parameters: 1
constructors:
DPTheory.HG05.TurnstileEvent.insert : {U : Type u_1} → (u : U) → DPTheory.HG05.TurnstileEvent.{u_1} U
DPTheory.HG05.TurnstileEvent.delete : {U : Type u_1} → (u : U) → DPTheory.HG05.TurnstileEvent.{u_1} U
DPTheory.HG05.TurnstileEvent.noop : {U : Type u_1} → DPTheory.HG05.TurnstileEvent.{u_1} U
@[reducible] def DPTheory.HG05.TurnstileStream.{u_1} : (U : Type u_1) → (T : Nat) → Type u_1 :=
fun (U : Type u_1) (T : Nat) => Fin T → DPTheory.HG05.TurnstileEvent.{u_1} U
inductive DPTheory.HG05.PresenceMode : Type
number of parameters: 0
constructors:
DPTheory.HG05.PresenceMode.threshold : DPTheory.HG05.PresenceMode
DPTheory.HG05.PresenceMode.nonzero : DPTheory.HG05.PresenceMode
def DPTheory.HG05.distinctCount.{u_1} : {U : Type u_1} →
  [DecidableEq.{u_1 + 1} U] →
    {T : Nat} →
      (mode : DPTheory.HG05.PresenceMode) → (x : DPTheory.HG05.TurnstileStream.{u_1} U T) → (t : Nat) → Real :=
fun {U : Type u_1} [inst : DecidableEq.{u_1 + 1} U] {T : Nat} (mode : DPTheory.HG05.PresenceMode)
    (x : DPTheory.HG05.TurnstileStream.{u_1} U T) (t : Nat) =>
  @Int.cast.{0} Real Real.instIntCast (@DPTheory.HG05.distinctCountInt.{u_1} U inst T mode x t)
def DPTheory.HG05.IsStrictTurnstile.{u_1} : {U : Type u_1} →
  [DecidableEq.{u_1 + 1} U] → {T : Nat} → (x : DPTheory.HG05.TurnstileStream.{u_1} U T) → Prop :=
fun {U : Type u_1} [inst : DecidableEq.{u_1 + 1} U] {T : Nat} (x : DPTheory.HG05.TurnstileStream.{u_1} U T) =>
  ∀ (t : Nat) (u : U),
    @LE.le.{0} Int Int.instLEInt (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))
      (@DPTheory.HG05.prefixCount.{u_1} U inst T x t u)
@[reducible] def DPTheory.HG05.EventReplaceAdj.{u_1} : {U : Type u_1} →
  [DecidableEq.{u_1 + 1} U] → {T : Nat} → (x y : DPTheory.HG05.TurnstileStream.{u_1} U T) → Prop :=
fun {U : Type u_1} [inst : DecidableEq.{u_1 + 1} U] {T : Nat} (x y : DPTheory.HG05.TurnstileStream.{u_1} U T) =>
  @DPTheory.HammingAdj.{u_1} T (DPTheory.HG05.TurnstileEvent.{u_1} U)
    (fun (a b : DPTheory.HG05.TurnstileEvent.{u_1} U) => @DPTheory.HG05.instDecidableEqTurnstileEvent.{u_1} U inst a b)
    x y
def DPTheory.HG05.EventAddRemoveAdj.{u_1} : {U : Type u_1} →
  {T : Nat} → (x y : DPTheory.HG05.TurnstileStream.{u_1} U T) → Prop :=
fun {U : Type u_1} {T : Nat} (x y : DPTheory.HG05.TurnstileStream.{u_1} U T) =>
  Or (@Eq.{u_1 + 1} (DPTheory.HG05.TurnstileStream.{u_1} U T) x y)
    (@Exists.{1} (Fin T) fun (tStar : Fin T) =>
      And (∀ (t : Fin T), @Ne.{1} (Fin T) t tStar → @Eq.{u_1 + 1} (DPTheory.HG05.TurnstileEvent.{u_1} U) (x t) (y t))
        (Or
          (@Eq.{u_1 + 1} (DPTheory.HG05.TurnstileEvent.{u_1} U) (x tStar) (@DPTheory.HG05.TurnstileEvent.noop.{u_1} U))
          (@Eq.{u_1 + 1} (DPTheory.HG05.TurnstileEvent.{u_1} U) (y tStar)
            (@DPTheory.HG05.TurnstileEvent.noop.{u_1} U))))
def DPTheory.HG05.IsOnline.{u_1} : {X : Type u_1} →
  {T : Nat} →
    (M :
        (Fin T → X) →
          @MeasureTheory.Measure.{0} (Fin T → Real)
            (@MeasurableSpace.pi.{0, 0} (Fin T) (fun (a : Fin T) => Real) fun (a : Fin T) => Real.measurableSpace)) →
      Prop :=
fun {X : Type u_1} {T : Nat}
    (M :
      (Fin T → X) →
        @MeasureTheory.Measure.{0} (Fin T → Real)
          (@MeasurableSpace.pi.{0, 0} (Fin T) (fun (a : Fin T) => Real) fun (a : Fin T) => Real.measurableSpace)) =>
  ∀ (k : Nat) (hk : @LE.le.{0} Nat instLENat k T) (x y : Fin T → X),
    (∀ (s : Fin T), @LT.lt.{0} Nat instLTNat (@Fin.val T s) k → @Eq.{u_1 + 1} X (x s) (y s)) →
      @Eq.{1}
        (@MeasureTheory.Measure.{0} (Fin k → Real)
          (@MeasurableSpace.pi.{0, 0} (Fin k) (fun (a : Fin k) => Real) fun (a : Fin k) => Real.measurableSpace))
        (@MeasureTheory.Measure.map.{0, 0} (Fin T → Real) (Fin k → Real)
          (@MeasurableSpace.pi.{0, 0} (Fin T) (fun (a : Fin T) => Real) fun (a : Fin T) => Real.measurableSpace)
          (@MeasurableSpace.pi.{0, 0} (Fin k) (fun (a : Fin k) => Real) fun (a : Fin k) => Real.measurableSpace)
          (@DPTheory.HG05.prefixProj T k hk) (M x))
        (@MeasureTheory.Measure.map.{0, 0} (Fin T → Real) (Fin k → Real)
          (@MeasurableSpace.pi.{0, 0} (Fin T) (fun (a : Fin T) => Real) fun (a : Fin T) => Real.measurableSpace)
          (@MeasurableSpace.pi.{0, 0} (Fin k) (fun (a : Fin k) => Real) fun (a : Fin k) => Real.measurableSpace)
          (@DPTheory.HG05.prefixProj T k hk) (M y))
@DPTheory.HG05.arbitraryUniverse_quarterPower_theorem.{u_1} : ∀ {U : Type u_1} [inst : DecidableEq.{u_1 + 1} U]
  {T : Nat} (hT : @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) T)
  {ε δ β : Real}
  (hε0 : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ε)
  (hε1 : @LE.le.{0} Real Real.instLE ε (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
  (hδ0 : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) δ)
  (hδ :
    @LE.le.{0} Real Real.instLE δ
      (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
        (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
        (@OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
            (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))
  (hβ0 : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) β)
  (hβ1 : @LT.lt.{0} Real Real.instLT β (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
  (mode : DPTheory.HG05.PresenceMode),
  @Exists.{u_1 + 1}
    (DPTheory.HG05.TurnstileStream.{u_1} U T →
      @MeasureTheory.Measure.{0} (Fin T → Real)
        (@MeasurableSpace.pi.{0, 0} (Fin T) (fun (a : Fin T) => Real) fun (a : Fin T) => Real.measurableSpace))
    fun
      (M_mech :
        DPTheory.HG05.TurnstileStream.{u_1} U T →
          @MeasureTheory.Measure.{0} (Fin T → Real)
            (@MeasurableSpace.pi.{0, 0} (Fin T) (fun (a : Fin T) => Real) fun (a : Fin T) => Real.measurableSpace)) =>
    And (@DPTheory.HG05.IsOnline.{u_1} (DPTheory.HG05.TurnstileEvent.{u_1} U) T M_mech)
      (And
        (@DPTheory.ProbApproxDP.{u_1, 0} (DPTheory.HG05.TurnstileStream.{u_1} U T) (Fin T → Real)
          (@MeasurableSpace.pi.{0, 0} (Fin T) (fun (a : Fin T) => Real) fun (a : Fin T) => Real.measurableSpace) M_mech
          (@DPTheory.HG05.EventReplaceAdj.{u_1} U inst T) ε δ)
        (And
          (@DPTheory.ProbApproxDP.{u_1, 0} (DPTheory.HG05.TurnstileStream.{u_1} U T) (Fin T → Real)
            (@MeasurableSpace.pi.{0, 0} (Fin T) (fun (a : Fin T) => Real) fun (a : Fin T) => Real.measurableSpace)
            M_mech (@DPTheory.HG05.EventAddRemoveAdj.{u_1} U T) ε δ)
          (∀ (x : DPTheory.HG05.TurnstileStream.{u_1} U T),
            @LE.le.{0} ENNReal ENNReal.instLE
              (@DFunLike.coe.{1, 1, 1}
                (@MeasureTheory.Measure.{0} (Fin T → Real)
                  (@MeasurableSpace.pi.{0, 0} (Fin T) (fun (a : Fin T) => Real) fun (a : Fin T) =>
                    Real.measurableSpace))
                (Set.{0} (Fin T → Real)) (fun (x : Set.{0} (Fin T → Real)) => ENNReal)
                (@MeasureTheory.Measure.instFunLike.{0} (Fin T → Real)
                  (@MeasurableSpace.pi.{0, 0} (Fin T) (fun (a : Fin T) => Real) fun (a : Fin T) =>
                    Real.measurableSpace))
                (M_mech x)
                (@Set.ofPred.{0} (Fin T → Real) fun (y : Fin T → Real) =>
                  @Exists.{1} (Fin T) fun (t : Fin T) =>
                    @LT.lt.{0} Real Real.instLT (DPTheory.HG05.arbErrorBound T ε δ β)
                      (@abs.{0} Real Real.lattice Real.instAddGroup
                        (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (y t)
                          (@DPTheory.HG05.distinctCount.{u_1} U inst T mode x
                            (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@Fin.val T t)
                              (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))
              (ENNReal.ofReal β))))
@DPTheory.HG05.arbErrorBound_quarterPower_rate : ∀ {T : Nat}
  (hT : @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) T) {ε δ β : Real}
  (hε0 : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ε)
  (hε1 : @LE.le.{0} Real Real.instLE ε (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
  (hδ0 : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) δ)
  (hδ :
    @LE.le.{0} Real Real.instLE δ
      (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
        (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
        (@OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
            (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))
  (hβ0 : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) β)
  (hβ1 : @LT.lt.{0} Real Real.instLT β (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))),
  @LE.le.{0} Real Real.instLE (DPTheory.HG05.arbErrorBound T ε δ β)
    (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
      (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
        (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
          (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
              (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                (@OfNat.ofNat.{0} Real (nat_lit 4000)
                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 4000) Real.instNatCast
                    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3999) (instOfNatNat (nat_lit 3999)))
                      (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3998) (instOfNatNat (nat_lit 3998)))))))
                (@Nat.cast.{0} Real Real.instNatCast (DPTheory.HG05.treeDepth T)))
              (Real.sqrt (@Nat.cast.{0} Real Real.instNatCast (DPTheory.HG05.treeDepth T))))
            (@Nat.cast.{0} Real Real.instNatCast (DPTheory.HG05.embedB T)))
          (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (DPTheory.HG05.calL T β)
            (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))))
        (Real.log
          (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
            (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) δ)))
      (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
        (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
          (@Nat.cast.{0} Real Real.instNatCast T)
          (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
            (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
            (@OfNat.ofNat.{0} Real (nat_lit 4)
              (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast
                (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                  (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))))
        (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow) ε
          (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
            (@OfNat.ofNat.{0} Real (nat_lit 3)
              (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                  (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
            (@OfNat.ofNat.{0} Real (nat_lit 4)
              (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast
                (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                  (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))))))
@DPTheory.HG05.strictTurnstile_quarterPower_corollary.{u_1} : ∀ {U : Type u_1} [inst : DecidableEq.{u_1 + 1} U]
  {T : Nat} (hT : @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) T)
  {ε δ β : Real}
  (hε0 : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ε)
  (hε1 : @LE.le.{0} Real Real.instLE ε (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
  (hδ0 : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) δ)
  (hδ :
    @LE.le.{0} Real Real.instLE δ
      (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
        (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
        (@OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
            (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))
  (hβ0 : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) β)
  (hβ1 : @LT.lt.{0} Real Real.instLT β (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))),
  @Exists.{u_1 + 1}
    (DPTheory.HG05.TurnstileStream.{u_1} U T →
      @MeasureTheory.Measure.{0} (Fin T → Real)
        (@MeasurableSpace.pi.{0, 0} (Fin T) (fun (a : Fin T) => Real) fun (a : Fin T) => Real.measurableSpace))
    fun
      (M_mech :
        DPTheory.HG05.TurnstileStream.{u_1} U T →
          @MeasureTheory.Measure.{0} (Fin T → Real)
            (@MeasurableSpace.pi.{0, 0} (Fin T) (fun (a : Fin T) => Real) fun (a : Fin T) => Real.measurableSpace)) =>
    And (@DPTheory.HG05.IsOnline.{u_1} (DPTheory.HG05.TurnstileEvent.{u_1} U) T M_mech)
      (And
        (@DPTheory.ProbApproxDP.{u_1, 0} (DPTheory.HG05.TurnstileStream.{u_1} U T) (Fin T → Real)
          (@MeasurableSpace.pi.{0, 0} (Fin T) (fun (a : Fin T) => Real) fun (a : Fin T) => Real.measurableSpace) M_mech
          (@DPTheory.HG05.EventReplaceAdj.{u_1} U inst T) ε δ)
        (And
          (@DPTheory.ProbApproxDP.{u_1, 0} (DPTheory.HG05.TurnstileStream.{u_1} U T) (Fin T → Real)
            (@MeasurableSpace.pi.{0, 0} (Fin T) (fun (a : Fin T) => Real) fun (a : Fin T) => Real.measurableSpace)
            M_mech (@DPTheory.HG05.EventAddRemoveAdj.{u_1} U T) ε δ)
          (∀ (x : DPTheory.HG05.TurnstileStream.{u_1} U T),
            @DPTheory.HG05.IsStrictTurnstile.{u_1} U inst T x →
              @LE.le.{0} ENNReal ENNReal.instLE
                (@DFunLike.coe.{1, 1, 1}
                  (@MeasureTheory.Measure.{0} (Fin T → Real)
                    (@MeasurableSpace.pi.{0, 0} (Fin T) (fun (a : Fin T) => Real) fun (a : Fin T) =>
                      Real.measurableSpace))
                  (Set.{0} (Fin T → Real)) (fun (x : Set.{0} (Fin T → Real)) => ENNReal)
                  (@MeasureTheory.Measure.instFunLike.{0} (Fin T → Real)
                    (@MeasurableSpace.pi.{0, 0} (Fin T) (fun (a : Fin T) => Real) fun (a : Fin T) =>
                      Real.measurableSpace))
                  (M_mech x)
                  (@Set.ofPred.{0} (Fin T → Real) fun (y : Fin T → Real) =>
                    @Exists.{1} (Fin T) fun (t : Fin T) =>
                      @LT.lt.{0} Real Real.instLT
                        (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                          (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                              (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                                (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                                  (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                                    (@OfNat.ofNat.{0} Real (nat_lit 4000)
                                      (@instOfNatAtLeastTwo.{0} Real (nat_lit 4000) Real.instNatCast
                                        (@Nat.instAtLeastTwoHAddOfNat
                                          (@OfNat.ofNat.{0} Nat (nat_lit 3999) (instOfNatNat (nat_lit 3999)))
                                          (@Nat.instNeZeroSucc
                                            (@OfNat.ofNat.{0} Nat (nat_lit 3998) (instOfNatNat (nat_lit 3998)))))))
                                    (@Nat.cast.{0} Real Real.instNatCast (DPTheory.HG05.treeDepth T)))
                                  (Real.sqrt (@Nat.cast.{0} Real Real.instNatCast (DPTheory.HG05.treeDepth T))))
                                (@Nat.cast.{0} Real Real.instNatCast (DPTheory.HG05.embedB T)))
                              (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                                (DPTheory.HG05.calL T β)
                                (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))))
                            (Real.log
                              (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                                (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) δ)))
                          (@HDiv.hDiv.{0, 0, 0} Real Real Real
                            (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                            (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
                              (@Nat.cast.{0} Real Real.instNatCast T)
                              (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                                (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                                (@OfNat.ofNat.{0} Real (nat_lit 4)
                                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast
                                    (@Nat.instAtLeastTwoHAddOfNat
                                      (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                                      (@Nat.instNeZeroSucc
                                        (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))))
                            (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow) ε
                              (@HDiv.hDiv.{0, 0, 0} Real Real Real
                                (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                                (@OfNat.ofNat.{0} Real (nat_lit 3)
                                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                                    (@Nat.instAtLeastTwoHAddOfNat
                                      (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                                      (@Nat.instNeZeroSucc
                                        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
                                (@OfNat.ofNat.{0} Real (nat_lit 4)
                                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast
                                    (@Nat.instAtLeastTwoHAddOfNat
                                      (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                                      (@Nat.instNeZeroSucc
                                        (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))))))
                        (@abs.{0} Real Real.lattice Real.instAddGroup
                          (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) (y t)
                            (@DPTheory.HG05.distinctCount.{u_1} U inst T DPTheory.HG05.PresenceMode.threshold x
                              (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@Fin.val T t)
                                (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))
                (ENNReal.ofReal β))))
```

</details>

## Appendix D · Reproduction files

Run from the project directory after saving the two blocks below under their indicated temporary names. This recipe builds a temporary module using the existing project dependencies. Use a fresh directory to prevent a stale HG05 artifact from entering the import path.

```bash
export PATH="$HOME/.elan/bin:$PATH"
set -eu
d=$(mktemp -d)
f=DPTheory/Papers/HG05_TurnstileQuarterPower.lean
mkdir -p "$d/DPTheory/Papers"
cp "$f" "$d/$f"
cmp "$f" "$d/$f"
lake env lean -R "$d" -o "$d/${f%.lean}.olean" "$d/$f"
ln -s "$PWD"/.lake/build/lib/lean/DPTheory.* "$d/"
for dep in "$PWD"/.lake/build/lib/lean/DPTheory/*; do
  if [ "${dep##*/}" != Papers ]; then ln -s "$dep" "$d/DPTheory/"; fi
done
export LEAN_PATH="$d:$(lake env printenv LEAN_PATH)"
lean /tmp/hg05_sweep.lean
lean /tmp/hg05_audit_probes.lean
```

<details>
<summary>/tmp/hg05_sweep.lean</summary>

```lean
module
import all DPTheory.Papers.HG05_TurnstileQuarterPower
import Lean
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let e ← getEnv
  let some idx := e.getModuleIdx? `DPTheory.Papers.HG05_TurnstileQuarterPower | throwError "absent"
  let mut total : Nat := 0
  let mut used : NameSet := {}
  let mut special : NameSet := {}
  let mut edges : Array (Name × Name) := #[]
  for (n, ci) in e.constants do
    if e.getModuleIdxFor? n != some idx then continue
    total := total + 1
    let axs ← liftCoreM (Lean.collectAxioms n)
    for a in axs do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do throwError "axiom {a} at {n}"
      used := used.insert a
    match ci with
    | .axiomInfo _ | .opaqueInfo _ => throwError "forbidden {n}"
    | _ => pure ()
    if Lean.isExtern e n then throwError "extern {n}"
    if let some imp := Lean.Compiler.getImplementedBy? e n then
      logInfo m!"implementation {n} => {imp}"
    if ci.isUnsafe || ci.isPartial then
      special := special.insert n
      logInfo m!"special {n} unsafe={ci.isUnsafe} partial={ci.isPartial} axioms={axs} type={ci.type} body={ci.value? (allowOpaque := true)}"
      if ci.isPartial then
        let some parent := e.find? n.getPrefix | throwError "parent missing"
        logInfo m!"parent {parent.name} unsafe={parent.isUnsafe} partial={parent.isPartial} typeEq={parent.type == ci.type} levelEq={parent.levelParams == ci.levelParams} recursive={← liftCoreM (Lean.Meta.isRecursiveDefinition parent.name)}"
    for dep in ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[] do
      if e.getModuleIdxFor? dep == some idx then edges := edges.push (n,dep)
  for (n, dep) in edges do
    if special.contains dep then logInfo m!"reference {n} -> {dep}"
  logInfo m!"checked {total} union {used.toList} exceptions {special.toList}"
  if total != 968 then throwError "count mismatch"
open DPTheory.HG05
set_option pp.funBinderTypes true
set_option pp.proofs true
#print TurnstileEvent
#print TurnstileStream
#print PresenceMode
#print distinctCount
#print IsStrictTurnstile
#print EventReplaceAdj
#print EventAddRemoveAdj
#print IsOnline
#check @arbitraryUniverse_quarterPower_theorem
#check @arbErrorBound_quarterPower_rate
#check @strictTurnstile_quarterPower_corollary
#print DPTheory.HammingAdj
#print DPTheory.HammingDist
#print hammingDist
#print DPTheory.ProbApproxDP
#print DPTheory.ApproxDP
#print DPTheory.EpsDeltaClose
#print prefixProj
#print activeUniverse
#print distinctCountInt
#print presenceInt
#print prefixCount
#print deltaEvent
#print arbErrorBound
#print treeDepth
#print embedDim
#print embedB
#print calL
set_option pp.all true
#print TurnstileEvent
#print TurnstileStream
#print PresenceMode
#print distinctCount
#print IsStrictTurnstile
#print EventReplaceAdj
#print EventAddRemoveAdj
#print IsOnline
#check @arbitraryUniverse_quarterPower_theorem
#check @arbErrorBound_quarterPower_rate
#check @strictTurnstile_quarterPower_corollary
```

</details>

<details>
<summary>/tmp/hg05_audit_probes.lean</summary>

```lean
import DPTheory.Papers.HG05_TurnstileQuarterPower
open DPTheory DPTheory.HG05 MeasureTheory
open scoped ENNReal
noncomputable section
namespace RoundOne
set_option maxHeartbeats 1600000

def mixed (T : ℕ) : TurnstileStream ℕ T := fun i =>
  match i.val with
  | 0 => .delete 17
  | 1 => .insert 42
  | 2 => .noop
  | _ => .insert 17

def fresh (T : ℕ) : TurnstileStream ℕ T := fun i => .insert i.val

lemma strictFresh (T : ℕ) : IsStrictTurnstile (fresh T) := by
  intro t u
  unfold prefixCount
  exact Finset.sum_nonneg fun i _ => by simp only [fresh, deltaEvent]; split_ifs <;> norm_num

example : distinctCountInt .threshold (mixed 4) 2 = 1 ∧
    distinctCountInt .nonzero (mixed 4) 2 = 2 ∧
    distinctCountInt .nonzero (mixed 4) 4 = 1 := by decide +kernel

example : EventReplaceAdj (mixed 4) (fun i => if i.val = 0 then .insert 99 else mixed 4 i) := by
  apply eventReplaceAdj_iff_eq_or_exists.mpr
  exact Or.inr ⟨0, fun i h => (ite_eq_right (show i.val ≠ 0 from fun e => h (Fin.ext e))).symm⟩

example : EventAddRemoveAdj (mixed 4) (fun i => if i.val = 0 then .noop else mixed 4 i) := by
  exact Or.inr ⟨0, fun i h => (ite_eq_right (show i.val ≠ 0 from fun e => h (Fin.ext e))).symm, Or.inr rfl⟩

theorem general {T : ℕ} (ht : 1 ≤ T) {ε δ β : ℝ} (a : 0 < ε) (b : ε ≤ 1)
    (c : 0 < δ) (d : δ ≤ 1/2) (e : 0 < β) (f : β < 1) (m : PresenceMode) :
    ∃ M : TurnstileStream ℕ T → Measure (Fin T → ℝ), IsOnline M ∧
      ProbApproxDP M EventReplaceAdj ε δ ∧ ProbApproxDP M EventAddRemoveAdj ε δ ∧
      1 - ENNReal.ofReal β ≤ M (mixed T) {y | ∀ t : Fin T,
        |y t - distinctCount m (mixed T) (t.val+1)| ≤ arbErrorBound T ε δ β} := by
  obtain ⟨M, ho, hr, ha, h⟩ := arbitraryUniverse_quarterPower_theorem (U := ℕ) ht a b c d e f m
  refine ⟨M, ho, hr, ha, ?_⟩
  let := hr.1 (mixed T)
  let S := {y : Fin T → ℝ | ∃ t : Fin T, arbErrorBound T ε δ β <
    |y t - distinctCount m (mixed T) (t.val+1)|}
  have hs : MeasurableSet S := by
    simp only [S, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun t => measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((measurable_pi_apply t).sub measurable_const))
  have eq : {y : Fin T → ℝ | ∀ t : Fin T,
      |y t - distinctCount m (mixed T) (t.val+1)| ≤ arbErrorBound T ε δ β} = Sᶜ := by
    ext; simp [S]
  rw [eq, prob_compl_eq_one_sub hs]
  exact tsub_le_tsub_left (h _) _

theorem strict {T : ℕ} (ht : 1 ≤ T) {ε δ β : ℝ} (a : 0 < ε) (b : ε ≤ 1)
    (c : 0 < δ) (d : δ ≤ 1/2) (e : 0 < β) (f : β < 1) :
    ∃ M : TurnstileStream ℕ T → Measure (Fin T → ℝ), IsOnline M ∧
      ProbApproxDP M EventReplaceAdj ε δ ∧ ProbApproxDP M EventAddRemoveAdj ε δ ∧
      M (fresh T) {y | ∃ t : Fin T,
        4000 * (treeDepth T : ℝ) * Real.sqrt (treeDepth T : ℝ) * (embedB T : ℝ) *
          (calL T β + 1) * Real.log (1 / δ) * ((T : ℝ) ^ ((1 : ℝ) / 4) / ε ^ ((3 : ℝ) / 4)) <
          |y t - distinctCount .threshold (fresh T) (t.val+1)|} ≤ ENNReal.ofReal β := by
  obtain ⟨M, ho, hr, ha, h⟩ := strictTurnstile_quarterPower_corollary (U := ℕ) ht a b c d e f
  exact ⟨M, ho, hr, ha, h _ (strictFresh T)⟩

#check general (T := 4) (ε := 1/2) (δ := 1/100) (β := 1/10) (by decide)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) .nonzero
#check strict (T := 4) (ε := 1/2) (δ := 1/100) (β := 1/10) (by decide)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def spec (U : Type) [DecidableEq U] (T : ℕ) (M : TurnstileStream U T → Measure (Fin T → ℝ)) :=
  IsOnline M ∧ ProbApproxDP M EventReplaceAdj 1 (1/2) ∧ ProbApproxDP M EventAddRemoveAdj 1 (1/2) ∧
  ∀ x, M x {y | ∃ t : Fin T, arbErrorBound T 1 (1/2) (1/2) <
    |y t - distinctCount .threshold x (t.val+1)|} ≤ ENNReal.ofReal (1/2)

example : ¬spec ℕ 4 (fun _ => 0) := by
  let : Nonempty (TurnstileStream ℕ 4) := ⟨mixed 4⟩
  exact fun h => zero_measure_not_probApproxDP _ _ _ h.2.1
example : ¬spec Unit 1 (fun x => Measure.dirac (fun t => distinctCount .threshold x (t.val+1))) :=
  fun h => (deterministic_distinctCount_not_probApproxDP .threshold 1 (by norm_num : (1:ℝ)/2 < 1)).1 h.2.2.1
example : ¬spec Unit 2 (fun x => Measure.dirac (fun _ => distinctCount .threshold x 2)) :=
  fun h => clairvoyant_not_isOnline h.1
#check embedVec_nonvacuity_witness
#check projBall_needed_witness
#check nonvacuity_arbitraryUniverse_witness

def zeros (U : Type) (T : ℕ) : TurnstileStream U T → Measure (Fin T → ℝ) :=
  fun _ => Measure.dirac (fun _ => 0)

lemma privateZeros (U : Type) (T : ℕ) (adj : TurnstileStream U T → TurnstileStream U T → Prop) :
    ProbApproxDP (zeros U T) adj 1 (1/2) := by
  refine ⟨fun _ => by unfold zeros; infer_instance, by norm_num, by norm_num, ?_⟩
  intro x y _ s _
  have h : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 1) := by
    simp
  exact le_trans (le_mul_of_one_le_left' h) le_self_add

lemma smallBound : arbErrorBound 2 1 (1/2) (1/2) = 2 := by
  have hL : 0 < calL 2 (1/2) := calL_pos (by decide) (by norm_num) (by norm_num)
  have hlam : 0 < calLam 1 (1/2) (arbK 2 1) :=
    calLam_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (one_le_arbK 1)
  have hD : (1:ℝ) ≤ treeDepth 2 := by exact_mod_cast one_le_treeDepth 2
  unfold arbErrorBound
  rw [min_eq_left]
  · norm_num
  have ha : 0 ≤ fixedA 2 (arbN 2 1) 1 := by unfold fixedA; positivity
  have hh : 0 ≤ calH 2 (calLam 1 (1/2) (arbK 2 1)) (1/2) := by unfold calH; positivity
  have hz : 0 ≤ calH0 2 (calLam 1 (1/2) (arbK 2 1)) (1/2) := by unfold calH0; positivity
  exact le_trans (by norm_num : ((2:ℕ):ℝ) ≤ 1 * 2)
    (mul_le_mul hD (by linarith) (by norm_num) (by positivity))

theorem smallPass : spec Unit 2 (zeros Unit 2) := by
  refine ⟨fun _ _ _ _ _ => rfl, privateZeros _ _ _, privateZeros _ _ _, ?_⟩
  intro x
  rw [smallBound, zeros, Measure.dirac_apply]
  have hn : (fun _ : Fin 2 => (0:ℝ)) ∉ {y : Fin 2 → ℝ | ∃ t : Fin 2, 2 <
      |y t - distinctCount .threshold x (t.val+1)|} := by
    rintro ⟨t, ht⟩
    rw [zero_sub, abs_neg, abs_of_nonneg (distinctCount_nonneg _ _ _)] at ht
    have hu := distinctCount_le_T .threshold x (t.val+1)
    norm_num at hu
    exact (not_lt.mpr hu) ht
  rw [Set.indicator_of_notMem hn]
  exact zero_le

lemma freshCount (T : ℕ) : distinctCount .threshold (fresh T) T = T := by
  have h : activeUniverse (fresh T) = Finset.range T := by
    ext u
    rw [mem_activeUniverse_iff, Finset.mem_range]
    simp only [fresh, TurnstileEvent.item?, Option.some.injEq]
    exact ⟨fun ⟨s, hs⟩ => hs ▸ s.isLt, fun hu => ⟨⟨u, hu⟩, rfl⟩⟩
  have hc : ∀ u ∈ Finset.range T, prefixCount (fresh T) T u = 1 := by
    intro u hu
    let j : Fin T := ⟨u, Finset.mem_range.mp hu⟩
    unfold prefixCount
    rw [Finset.sum_eq_single j]
    · simp [j, fresh, deltaEvent, Finset.mem_range.mp hu]
    · intro i _ hij
      have hne : i.val ≠ u := fun h' => hij (Fin.ext h')
      simp [fresh, deltaEvent, hne]
    · simp
  unfold distinctCount distinctCountInt
  rw [h, Finset.sum_congr rfl (show ∀ u ∈ Finset.range T,
    presenceInt .threshold (prefixCount (fresh T) T u) = (1:ℤ) from
    fun u hu => by rw [hc u hu]; simp [presenceInt])]
  simp

lemma largeBound (T : ℕ) (ht : T = 2^128) (β : ℝ) (hb0 : 1/10 ≤ β) (hb1 : β < 1) :
    arbErrorBound T 1 (1/2) β < (T : ℝ) / 2 := by
  have ht1 : 1 ≤ T := by rw [ht]; norm_num
  have htR : (T : ℝ) = 2^128 := by rw [ht]; norm_num
  have hd : treeDepth T = 129 := by rw [treeDepth, ht, Nat.clog_pow _ _ (by decide)]
  have hb : (embedB T : ℝ) ≤ 260 := by
    have hh : embedDim T ≤ 130 := Nat.clog_le_of_le_pow (by rw [ht]; norm_num)
    unfold embedB
    exact_mod_cast (show 2 * embedDim T ≤ 260 by omega)
  have hβ : 0 < β := by linarith
  have hl : calL T β ≤ 140 := by
    unfold calL
    rw [htR, hd]
    refine le_trans (Real.log_le_log (by positivity) (show (2:ℝ) * 2^128 * ↑(129:ℕ) / β ≤ 2^140 by rw [div_le_iff₀ hβ]; push_cast; linarith)) ?_
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hln : Real.log (1 / (1 / 2)) ≤ 1 := by norm_num; linarith [Real.log_two_lt_d9]
  have hln0 : 0 < Real.log (1 / (1 / 2)) := Real.log_pos (by norm_num)
  have hl0 := calL_pos ht1 hβ hb1
  have hs : Real.sqrt (treeDepth T : ℝ) ≤ 12 := by
    rw [Real.sqrt_le_iff, hd]; norm_num
  have hq : (T : ℝ) ^ ((1:ℝ)/4) = 2^32 := by
    rw [htR, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hr := arbErrorBound_quarterPower_rate ht1 (ε := 1) (δ := 1/2) (β := β)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ hb1
  rw [Real.one_rpow, div_one, hq] at hr
  apply lt_of_le_of_lt hr
  have hd' : (treeDepth T : ℝ) ≤ 129 := by exact_mod_cast hd.le
  calc
    _ ≤ (4000:ℝ) * 129 * 12 * 260 * (140 + 1) * 1 * 2^32 := by gcongr
    _ < (T:ℝ) / 2 := by rw [htR]; norm_num

theorem largeReject : ¬spec ℕ (2^128) (zeros ℕ (2^128)) := by
  suffices ∀ T : ℕ, T = 2^128 → ¬spec ℕ T (zeros ℕ T) from this _ rfl
  intro T ht h
  have hp : 0 < T := by rw [ht]; norm_num
  let j : Fin T := ⟨T - 1, by omega⟩
  have hj : j.val + 1 = T := by dsimp [j]; omega
  have hbad := h.2.2.2 (fresh T)
  unfold zeros at hbad
  rw [Measure.dirac_apply_of_mem] at hbad
  · have hh : ENNReal.ofReal (1 / 2) < 1 := by simp
    exact (not_lt.mpr hbad) hh
  · refine ⟨j, ?_⟩
    rw [hj, freshCount, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    exact lt_of_lt_of_le (largeBound T ht (1/2) (by norm_num) (by norm_num)) (half_le_self (by positivity))

#print axioms largeReject
#print axioms smallPass
#print axioms general
#print axioms strict

theorem inputIndependentImpossible (T : ℕ) (ht : T = 2^128)
    (μ : Measure (Fin T → ℝ)) [IsProbabilityMeasure μ] :
    ¬∀ x : TurnstileStream ℕ T, μ {y | ∃ t : Fin T, arbErrorBound T 1 (1/2) (1/10) <
      |y t - distinctCount .threshold x (t.val+1)|} ≤ ENNReal.ofReal (1/10) := by
  intro h
  have hp : 0 < T := by rw [ht]; norm_num
  let j : Fin T := ⟨T - 1, by omega⟩
  have hj : j.val + 1 = T := by dsimp [j]; omega
  let z : TurnstileStream ℕ T := fun _ => .noop
  have hz : distinctCount .threshold z T = 0 := by
    have ha : activeUniverse z = ∅ := by ext; simp [mem_activeUniverse_iff, z, TurnstileEvent.item?]
    simp [distinctCount, distinctCountInt, ha]
  let E := arbErrorBound T 1 (1/2) (1/10)
  have he : E < (T:ℝ)/2 := largeBound T ht (1/10) le_rfl (by norm_num)
  let bad := fun x : TurnstileStream ℕ T =>
    {y : Fin T → ℝ | ∃ t : Fin T, E < |y t - distinctCount .threshold x (t.val+1)|}
  have cover : Set.univ ⊆ bad z ∪ bad (fresh T) := by
    intro y _
    by_cases h' : E < |y j|
    · exact Or.inl ⟨j, by rw [hj, hz, sub_zero]; exact h'⟩
    · right
      refine ⟨j, ?_⟩
      rw [hj, freshCount]
      linarith [le_abs_self (y j), neg_le_abs (y j - (T:ℝ))]
  have hh := (measure_mono (μ := μ) cover).trans ((measure_union_le _ _).trans (add_le_add (h z) (h (fresh T))))
  rw [measure_univ, ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hh
  exact (not_lt.mpr hh) (by norm_num)
#print axioms inputIndependentImpossible
end RoundOne
```

</details>

```text
'RoundOne.largeReject' depends on axioms: [propext, Classical.choice, Quot.sound]
'RoundOne.smallPass' depends on axioms: [propext, Classical.choice, Quot.sound]
'RoundOne.general' depends on axioms: [propext, Classical.choice, Quot.sound]
'RoundOne.strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'RoundOne.inputIndependentImpossible' depends on axioms: [propext, Classical.choice, Quot.sound]
```
