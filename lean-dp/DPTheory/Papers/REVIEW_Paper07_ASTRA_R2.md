# Paper 7 · Round 2 Lean sign-off audit

**MINOR REVISION.** The substantive Round-1 proof gaps are closed for the discrete variants and the finite-state model in the file. I found no P0 trust failure or remaining P1 proof gap in those results. The remaining corrections concern the scope and cross-references. The most important qualification is that D.2 proves a sufficient length independent of the domain size, with a weaker explicit rate than the displayed Θ rate in the paper.

Line references use the audited 11,195-line Lean file and the verified source `sources/prob09_book.tex`. The Round-1 baseline is `REVIEW_Paper07_ASTRA.md`.

## Corrections for sign-off

1. **P2 · Scope of Appendix A and B.** Lean 140–146 describes Task 3 as a Gap-Hamming-Distance / F₂ baseline. TeX 749–754 and 843–849 give a reduction for F₀ and Fₚ with 0 < p < 1. Gap-Hamming is a comparison in the remark at 854. List the omitted reduction explicitly. The barrier at TeX 891 is Theorem **B.1** in this source. Proposition B.1 at 861 increments the lemma counter, while `appthm` has a separate section counter (TeX 12–15). Using just `thm:app-barrier` also avoids the erroneous B.2.
2. **P2 · Disclosure and witness references.** Lean 541 and 557 point to a nonexistent §6.5. Cite §6.7 and `witness_negControl_pan_indiscrete_vs_discrete` at 10960. That witness tests the fixed-length predicate. At 11077–11080 the D.2 witness comment also advertises finite space. Its conclusion only retains privacy and utility. Either mention that space follows from the parent theorem or retain the space conjunct.
3. **P2 · Make the table's exact scope easier to verify.** At 36 specify Binary Sum, the changed cap denominator ln(4/β), and the all-true specialization for singleton tasks. At 40 label the bundled D.2 threshold as a conservative log-squared sufficient length. The general asymptotic exclusion at 147–149 and the formula at 10637–10640 keep this from being a false formal claim. The sharper Θ statement is not certified. No change to a mathematical proof is needed for these disclosures.

## Round-1 disposition

### P1.1 · Closed for Binary Sum and Binary Median

**Hash and overflow.** TeX 271–358, Lean 2299–2720. The coefficient vector has type `Fin k → GaloisField 2 r`. At 2323 the proof interpolates at distinct nodes, handles empty nodes and the zero polynomial separately, and pads coefficients to k. Translation gives equal fiber sizes. The user injection and balanced remainder projection use a fixed finite enumeration, so the projection need not be the paper's literal bit ordering. Divisibility ensures uniform fibers. At 2491 every assignment on m distinct IDs for m ≤ k has count times Bᵐ equal to the full seed count. This is stronger than a collision bound.

The argument at 2574 double-counts k-subsets entirely in one bucket. For input set U the bad seed fraction is bounded by (|U| / (B(C+1−k)))ᵏ when the denominator is positive. This also covers |U| < k. The standalone cardinal inequality can degenerate for k > C. The application at 2765 and 3095–3215 proves 1 ≤ k ≤ C, C ≥ 64, C+1−k > 7C/8 and B ≥ 3T/C. The ratio is at most 8/21. Each bucket costs ≤ β/(16T), and B < T suffices for the allocated β/2. The bridge at 2721 uses distinct IDs to count true records. No no-overflow assumption survives in the final guarantee. The hash is sampled independently of the stream.

**Real threshold and space.** Lean 2694 uses the first integer strictly beyond Δ, floor(Δ)+1, and bounds the tail by 2 exp(−αΔ). The cap is floor(εΔ/ln(4/β)), versus ln(2/β) for continuous noise. This pays for the factor two while retaining the paper's lower threshold on Δ. At 3012–3327, C > T uses a single counter capped at T with noise rate ε/T and ≤ ceil(log₂(T+1)) bits. C = T belongs to the polynomial branch. There the seed and counters are the actual state, with ≤ kr + B ceil(log₂(C+1)) bits, k = 2 ceil(ln(16T/β)), r = max(1, ceil(log₂ N), ceil(log₂ B)). Only the seed cost is an equality. The bounds B < 6T/C and C ≥ εΔ/(2 ln(4/β)) give the intended scaling. Both evaluation identities hold without a utility promise. Privacy quantifies over all lists, even beyond T. Utility quantifies over length ≤ T and `OnePerUser`. The singleton count follows by setting every bit true and using the elementary identities. The endpoint itself concludes Binary Sum.

**Median.** TeX 741–747 and 861–887, Lean 722 and 3330–3627. The product algorithm runs on complemented and original payloads without changing IDs. The evaluation law realizes independent copies. The proof composes two ε/2 guarantees even for a user contributing both bits. Comparison returns false on ties. Two β/2 errors cover invalid rank under the exact 64 ln(4/β) ln(32T/β)/ε hypothesis. Storage is bounded by twice the corresponding half-budget branch. This is a one-pass product machine.

### P1.2 · Closed for the requested existence, space and domain independence

**Hash.** Lean 7805–7822, 10286–10419. `PairwiseCollisionHash` specifies only collision probability ≤ 2⁻ℓ with a finite PMF seed. The new instance is a uniform two-coefficient polynomial, including slope zero, at r = max(ceil(log₂ d), ℓ). Equal output pairs are counted over 2^ℓ disjoint diagonal fibers, using distinct inputs. The bijection to bit vectors preserves equality. The seed cost is exactly 2r bits. The final theorem takes no hash oracle.

**Reachability.** TeX 1190–1221, Lean 10421–10635. The finite sum type decodes injectively. The proof uses the first marginal of the actual intrusion law and extracts draws from nonzero support. It bounds counters for every clipped draw, including bad utility or collision events. At the split the second phase has offset zero. The initial state and t = n are included. Writing L(x) = ceil(log₂ x), the codebook cost is at most

    1 + 2r + max( L(n₁+1) + ℓ L(2K₁+n₁+1),
                  L(n₂+1) + ℓ + L(2K₂+n₂+1) + L(d+1) ).

The tag, both possible clocks, signature and optional candidate are charged. This bounds reachable persistent memory. The ambient type remains infinite, and there is no separate executable finite transition implementation. The paper's arbitrary-kernel model charges stored state. Neither temporary arithmetic workspace nor an executable sampler is certified.

**Length and endpoints.** The general privacy theorem at 8993 holds for every n ≥ 20 on all length-n streams under Hamming adjacency at every t in 0…n, with both measurable spaces explicitly top. The utility theorem at 9788 requires the two original numerical inequalities from TeX 1170–1184, plus frequency ≥ 4n/5. These can be used with the affine instance even below the bundled threshold. At 10639–10854 the proof derives all three lower bounds for every n ≥ ceil(10000 ln²(20/(ε min(δ,β)))/ε). At 10867 the same algorithm has privacy, failure < β, reachable containment and the bit bound. For fixed ε = 1 and β = 1/8 as δ tends to zero, the sufficient length grows as log²(1/δ), while the displayed paper rate grows as log(1/δ) log log(1/δ). The former proves domain independence and does not establish the latter.

### P1.3 · Closed with the disclosed approximate variant

TeX 103–121 and 425–447, Lean 170–232, 3887–3935, 4107–4129, 4342–4355, 4580–4790. The union relation includes both directions of insertion/deletion and substitution. Reflexivity is harmless for nonnegative budgets. The metric bounds are 1 for add/remove and 2 for substitution. Both privacy proofs use the mixed bound. The pure proof controls normalized probabilities with the same-candidate monotone shift and the different-candidate sum bound.

The finite state is `Fin d × Fin (T+1)` for d > 0, with zero decoding to the hub. A prefix count never exceeds prefix length. Saturation cannot change a valid execution. The evaluation laws transport both mechanisms to the bounded subtype with both neighbors of length ≤ T. The certified upper bound is L(d)+L(T+1). The pure margin uses actual length/2 + ln(d/β)/ε. The approximate mechanism uses rate ε/2 and threshold 2 + ceil(2 ln(2/δ)/ε), with a further ceil(2 ln(1/β)/ε) in doubled excess. This change from continuous Laplace is disclosed at 38 and 132–136. The approximate endpoint requires discrete output observations. No space optimality claim is needed.

### P1.4 and P2 · Substantive overclaims removed, minor text corrections above

The coverage table and scope section distinguish the pointwise external communication premise, PMF kernels, omitted continuous variants, the rank-only lemma and the omitted four-copy protocol and M bound. They exclude the prime-field variant, barrier, extended Appendix C, D.1–D.2 and frontier commentary. The local state privacy step is described as local. Public DISJ error is ≤ 1/4 (831, 1714), and bad-event probability is ≤ 3δ₀/2 (8470). The collision interface no longer suggests uniform seeds. The generic pan predicates remain parameterized by measurable spaces and now document the raw-observation caveat. The fixed-length witness demonstrates the risk under indiscrete observations.

### Regression comparison

I recovered the first 8,669 lines of the earlier scratch copy. Its SHA-256 was `6ca038547555c9a56c117e7b03ab667ddc4051664fcb62cab625dd134465f2de`, matching Round 1. A line comparison gives the following checks.

* Old 486–2223 equal current 558–2295. At 1870 the Binary Sum conclusion still has strict coefficient c₀ ln(5/4)/36 and additive L(T+1). The pointwise `hGJ` concerns only blackboard protocols at the derived sizes. There is no Lean proof of an absolute uniform constant. The compiled parameter witness supplies neither that premise nor a private estimator.
* Old 3121–5920 equal current 4792–7591. The master at 6798 still uses discrete state, standard real output, substitution privacy, length 2bmd′ and the 2m frequency promise, with strict constant |2ᵖ−2|/32. The three corollaries remain intact, including the stronger all-stream utility assumption in the superlinear wrapper at 7346. The bounded-frequency form is available from the master.
* In the old D.2 block through 8601, changes are headings, documentation and the interface rename. The joint privacy and utility proofs retain the same collision bounds, path-independence condition, coupling and error budgets. The new section instantiates these results without weakening their hypotheses.

## CompiledWitnesses review

All eight are genuine theorem declarations at 10908–11104. The negative controls and positive examples have different logical strength.

| Lines | Witness | What the conclusion tests |
|---|---|---|
| 10912 | Zero measure | Raw ApproxDP accepts zero. Both probability guards reject it on Unit by mass on the universe. |
| 10927 | Event adjacency | [true] to [false] is substitution only. This supplies one direction of separation. The reverse is in my probes. |
| 10949 | Overflow | Two distinct true users with constant hash and cap one give one instead of two. This isolates capping bias outside the theorem's chosen parameter regime. |
| 10960 | Indiscrete leakage | The same raw-bit machine passes at zero budgets under bottom spaces and fails on a singleton joint observation at t = 1 under top spaces. |
| 11005 | Theorem 1 | At T = 100, ε = 0.2, Δ = 3, the sizes are positive and two promise classes have explicit inputs. |
| 11029 | Theorem 2 | T = N = 100, Δ = 2000, ε = 1, β = 1/4. The premises are satisfiable. This easy large-cap case would also admit constant zero as an accurate answer. The witness drops storage. |
| 11066 | Theorem 3 | For d = 8, T = 100, the pure machine has a ten-bit upper bound and mixed privacy. The witness projects away utility. |
| 11081 | D.2 | At the bundled minimum length and d = 4, the all-zero stream has failure < 1/8 alongside pan-privacy. The projection drops space as noted above. |

## Independent adversarial checks

The final scratch probes imported the freshly generated Paper07 module and exited 0 without diagnostics. No counterexample to a stated endpoint survived. The following distinctions mattered.

* With adjacency identically false, zero measures still fail both guarded predicates for arbitrary budgets on Unit. Every Bool PMF also has nonzero measure. The unrestricted event inequality alone would miss this failure.
* The empty stream and [true] are mixed neighbors of different lengths. A user emitting both bits is adjacent to empty and violates the utility promise. I applied the median endpoint to this deletion pair for every measurable event, and its utility to four different true users at Δ = 1, where false is invalid. The large ε in this test makes the small example admissible.
* For the Round-1 stress case T = N = 4096, ε = 1, β = 1/4, Δ = 1200, Lean proves the threshold and C = 432. I obtained the failure bound on all 4096 distinct true users and the polynomial branch storage inequality for that same machine. This is a meaningful error target below T. The Round-1 constant-hash attack cannot substitute its seed law for this one. A separate exact-cap calculation produces C = 4096 at Δ = 1 and ε = 4096 ln 16.
* At d = 1 and T = 0 the pure finite machine needs zero bits. At T = 1 the two-item constant stream provably breaks equality between the saturated and unbounded states. This is out of scope, confirming the need for the length guard. The approximate endpoint also proves actual utility on four identical items at T = 4, d = 2, ε = 100 and δ = β = 1/4.
* At n = 21, d = 2 with the affine seed, every t ≤ 21 has a finite code of positive state mass on the constant stream. This includes initialization, split 10 and endpoint 21. It tests reachability below the utility threshold without assuming utility. The file's D.2 witness separately exercises utility at equality with the sufficient length.

## Trust and reproduction

Lean 4.37.0, aarch64, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. The requested direct compile exited **0 with 0 errors and 0 warnings**, 56 axiom summaries and the 1,217-declaration gate. The source hash remained unchanged. No existing Lean file, build specification or prior report was edited. No leanchecker run was performed.

| SHA-256 | Digest |
|---|---|
| Lean before | `fd70cf4432e8fdfb78501b927bf7aece6839d7a9d562a0da30a37bdb9eb780d7` |
| Lean after | `fd70cf4432e8fdfb78501b927bf7aece6839d7a9d562a0da30a37bdb9eb780d7` |
| TeX | `5b82998562a2c4b37b5bf9e3f922c150f557e34d31b65c252a7f357e47ce5fcd` |

The gate at 11168–11195 is the last command, with nothing declared after it. A source scan found no proof holes, native decision shortcuts, custom axioms, earlier command elaborators or unsafe helpers written by the author. I compared the entire original byte prefix of the scratch copy and appended the independent command below. It enumerates the current module map including private and generated entries, with **no suffix exemptions**. The second elaboration exited 0. The independent count was **1,217 distinct names** and the exact transitive axiom union was **{Quot.sound, Classical.choice, propext}**. All four flags are accounted for. For each of `BMState` and `TwoPhaseState`, Lean generates a `ctorIdx` with an implementation mapping to its own unsafe `ctorIdx._impl`. There were no other implementation mappings or unsafe entries and no partial, opaque, local axiom or extern entries. This uses Lean's own axiom collector and installed dependency artifacts. It does not independently replay the dependency kernel proofs.

The scratch directory was `/tmp/p07r2.gBXFcs`. The sweep output is in `sweep.log`. I generated a fully qualified `#check` for every name in the declaration column at 33–40. All 61 resolved in the imported module (`Names.lean`, `names.log`, exit 0). The probes below are included for reproduction after scratch cleanup.

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp
lake env lean DPTheory/Papers/Paper07_StreamingPanDP.lean
```

For the independent pass use a fresh temporary directory t and set f to the relative Lean path above. Copy the file to the same relative path under t, append the following command and run `lake env lean -j2 -R "$t" -o "$t/${f%.lean}.olean" "$t/$f"`. For imports put t first on the Lake Lean path and expose the existing DPTheory dependency artifacts under that temporary package root. The scratch package used symlinks for those dependencies and its own Papers directory.

```lean
open Lean Elab Command in
run_cmd do
  let e ← getEnv
  let mut names : NameSet := {}
  let mut axs : NameSet := {}
  for (nm, ci) in e.constants.map₂.toList do
    names := names.insert nm
    for a in (← liftCoreM (Lean.collectAxioms nm)) do axs := axs.insert a
    let ib := Lean.Compiler.getImplementedBy? e nm
    if ci.isUnsafe || ci.isPartial || ib.isSome || Lean.isExtern e nm || (match ci with | .axiomInfo _ | .opaqueInfo _ => true | _ => false) then
      logInfo m!"FLAG {nm} unsafe {ci.isUnsafe} partial {ci.isPartial} impl {ib} extern {Lean.isExtern e nm}"
  logInfo m!"R2 {names.toList.length} AXIOMS {axs.toList}"

```

### Scratch probes

```lean
import DPTheory.Papers.Paper07_StreamingPanDP
open DPTheory DPTheory.Papers.Paper07 MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace R2
example (ε δ : ℝ) : ¬ ProbApproxDP (fun _ : Unit => (0 : Measure Bool)) (fun _ _ => False) ε δ ∧
    ¬ ProbPureDP (fun _ : Unit => (0 : Measure Bool)) (fun _ _ => False) ε := by
  constructor <;> intro h <;> have hh := (h.1 ()).measure_univ <;> simp at hh
example (p : PMF Bool) : p.toMeasure ≠ (0 : Measure Bool) := by
  intro h
  have hh : p.toMeasure Set.univ = 1 := measure_univ
  simp [h] at hh
example : EventAdj ([] : List Bool) [true] ∧ ¬ EventSubstAdj [] [true] :=
  ⟨Or.inr (Or.inr (Or.inr ⟨[], [], true, rfl, rfl⟩)), fun h => by cases h.1⟩
def mixed : UserStream (Fin 4) Bool := [(0,true),(0,false)]
example : UserAddRemoveAdj mixed [] ∧ ¬ OnePerUser mixed :=
  ⟨Or.inr (Or.inl ⟨0,rfl⟩), by unfold OnePerUser mixed; decide⟩
def ones : UserStream (Fin 4) Bool := [(0,true),(1,true),(2,true),(3,true)]
example : OnePerUser ones ∧ ¬ ValidBinaryMedian ones 1 false := by
  refine ⟨by unfold OnePerUser ones; decide, ?_⟩
  change ¬ ((4 : ℝ) / 2 - 1 ≤ 0)
  norm_num
example : ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (A : MultiPassStreamingAlg (Fin 4 × Bool) S Bool 1),
    ((A.eval ones).toMeasure {y | ¬ ValidBinaryMedian ones 1 y}).toReal ≤ 1 / 4 ∧
    ∀ E : Set Bool, MeasurableSet E → (A.eval mixed).toMeasure E ≤
      ENNReal.ofReal (Real.exp 1000000) * (A.eval []).toMeasure E := by
  have h : 64 * Real.log (4 / (1 / 4)) * Real.log (32 * (4 : ℝ) / (1 / 4)) / 1000000 ≤ 1 := by
    norm_num
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 512)
    have h3 := Real.log_pos (by norm_num : (1 : ℝ) < 16)
    nlinarith
  obtain ⟨S, f, ne, A, dp, u, _⟩ := theorem2_binaryMedian_endToEnd (N := 4) (T := 4)
    (ε := 1000000) (β := 1/4) (Δ := 1) (by decide) (by norm_num) (by norm_num) (by norm_num) h
  exact ⟨S, f, ne, A, u ones (by decide) (by unfold OnePerUser ones; decide),
    dp.2.2 mixed [] (Or.inr (Or.inl ⟨0,rfl⟩))⟩

lemma stress : 32 * Real.log (2 / (1/4)) * Real.log (16 * (4096 : ℝ) / (1/4)) / 1 ≤ 1200 ∧
    thm2_C 1 (1/4) 1200 = 432 := by
  have l := Real.log_two_gt_d9
  have u := Real.log_two_lt_d9
  constructor
  · rw [show (2 : ℝ)/(1/4) = 2^3 by norm_num, show (16 : ℝ)*4096/(1/4) = 2^18 by norm_num,
        Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  · unfold thm2_C
    rw [show (4 : ℝ)/(1/4) = 2^4 by norm_num, Real.log_pow, Nat.floor_eq_iff (by positivity)]
    push_cast
    constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_lt_iff₀ (by positivity)]; linarith
example : 64 ≤ thm2_C 1 (1/4) 1200 ∧ thm2_B 4096 1 (1/4) 1200 < 4096 := by
  have h := thm2_case2_param_bounds (N := 4096) (T := 4096) (ε := 1) (β := 1/4) (Δ := 1200)
    (by decide) (by norm_num) (by norm_num) (by norm_num) stress.1 (by rw [stress.2]; decide)
  exact ⟨h.1,h.2.2.2.2.1⟩
example : thm2_C (4096 * Real.log (4 / (1/4))) (1/4) 1 = 4096 := by
  have h : 0 < Real.log (4 / (1/4)) := Real.log_pos (by norm_num)
  unfold thm2_C
  rw [mul_one, mul_div_cancel_right₀ _ h.ne']
  norm_num
example : (BMState.bmPureStreamingAlg (d := 1) 0 1).spaceBits ≤ 0 := by
  have h := BMState.bmPureStreamingAlg_endToEnd (d := 1) 0 (ε := 1) (β := 1/4)
    (by norm_num) (by norm_num) (by norm_num)
  exact h.1.trans (by decide)
example : BMState.decodeFinite ([(0 : Fin 2),0].foldl (BMState.finiteUpdate 1) (0,0)) ≠
    BMState.run [(0 : Fin 2),0] := by decide
example : let _ : MeasurableSpace (Option (Fin 2)) := ⊤
          let _ : DiscreteMeasurableSpace (Option (Fin 2)) := ⟨fun _ => trivial⟩
          (((BMState.bmApproxStreamingAlg (d := 2) 4 100 (1/4) (by norm_num)).eval
            [0,0,0,0]).toMeasure {o | o ≠ some 0}).toReal ≤ 1/4 := by
  intro inst disc
  apply (BMState.bmApproxStreamingAlg_endToEnd (d := 2) 4 (ε := 100) (δ := 1/4) (β := 1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2 0 _ (by decide)
  have a : ⌈2 * Real.log (2 / (1/4)) / 100⌉₊ ≤ 1 := by
    rw [Nat.ceil_le]; push_cast; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2/(1/4))]
  have b : ⌈2 * Real.log (1 / (1/4)) / 100⌉₊ ≤ 1 := by
    rw [Nat.ceil_le]; push_cast; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/(1/4))]
  unfold BMState.bmApproxThresh
  change 4 + (2 + _) + _ ≤ 2 * 4
  omega

example (t : ℕ) (ht : t ≤ 21) :
    let ℓ := twoPhase_ell 21 (1/4) (1/8)
    have hl : 1 ≤ ℓ := (twoPhase_ell_bounds (n := 21) (δ := 1/4) (β := 1/8)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    let H := affineGF2Hash 2 ℓ hl
    let A := twoPhaseAlg (d := 2) (n := 21) (ε := 1) (δ := 1/4) (β := 1/8)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) H
    ∃ fs : TwoPhaseFiniteState H.Seed 2 21 ℓ (twoPhase_K1 21 1 (1/4) (1/8)) (twoPhase_K2 1 (1/4)),
      A.stateAfter ((List.replicate 21 (0 : Fin 2)).take t) fs.toState ≠ 0 := by
  intro ℓ hl H A
  obtain ⟨s,hs⟩ := (A.stateAfter ((List.replicate 21 (0 : Fin 2)).take t)).support_nonempty
  have hp := (PMF.mem_support_iff _ _).mp hs
  obtain ⟨fs,hfs⟩ := twoPhaseAlg_reachable_in_finiteState (n := 21) (ε := 1) (δ := 1/4) (β := 1/8)
    (σ := List.replicate 21 (0 : Fin 2)) (st := s) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) H List.length_replicate ht hp
  exact ⟨fs, by rw [hfs]; exact hp⟩
end R2
namespace R2
example :
    ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (A : MultiPassStreamingAlg (Fin 4096 × Bool) S ℤ 1)
      (σ : UserStream (Fin 4096) Bool), OnePerUser σ ∧ σ.length = 4096 ∧ binarySum σ = 4096 ∧
        ((A.eval σ).toMeasure {y : ℤ | (1200 : ℝ) < |(y : ℝ) - 4096|}).toReal ≤ 1/4 ∧
        A.spaceBits ≤ thm2_B 4096 1 (1/4) 1200 * Nat.clog 2 433 +
          thm2_k 4096 (1/4) * thm2_r 4096 4096 1 (1/4) 1200 := by
  obtain ⟨S, f, ne, A, _, u, sp⟩ := theorem2_bucketCapping_endToEnd (N := 4096) (T := 4096)
    (ε := 1) (β := 1/4) (Δ := 1200) (by decide) (by norm_num) (by norm_num) (by norm_num) stress.1
  let σ : UserStream (Fin 4096) Bool := (Finset.univ : Finset (Fin 4096)).toList.map (fun x => (x,true))
  have h1 : OnePerUser σ := by simp [OnePerUser, σ, Function.comp_def, Finset.nodup_toList]
  have hl : σ.length = 4096 := by simp [σ]
  have hb : binarySum σ = 4096 := by
    refine (binarySum_eq_length_of_all_true ?_).trans hl
    intro p hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    rfl
  refine ⟨S,f,ne,A,σ,h1,hl,hb,?_,?_⟩
  · have hu := u σ hl.le h1
    rw [hb] at hu
    push_cast at hu
    exact hu
  · rw [ite_eq_right (by rw [stress.2]; decide), stress.2] at sp
    exact sp
end R2
```
