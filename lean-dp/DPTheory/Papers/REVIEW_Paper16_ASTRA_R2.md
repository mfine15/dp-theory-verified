# Paper 16 · Round 2 Lean 4 audit

**MINOR REVISION · 0 P0, 0 P1, 1 residual P2.** All three substantive Round‑1 repairs hold in the stated finite-dimensional scope. I would withhold clean sign-off because the witness documentation still overstates what is tested, and the previous two-stage skip-pilot risk test was removed. The universal results survive the tests below.

Reviewed 2026-12-16. L refers to [the audited module](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper16_Waterfilling.lean), T to [the manuscript](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/paper1_waterfilling_book.tex). Finding IDs follow [Round 1](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/REVIEW_Paper16_ASTRA.md).

## What still needs work

**P2-3 remains open.** The summary at L116–120 promises full constructions and inequalities. Four comparisons of comments, types and proof terms explain the verdict.

1. **Theorem 4.** L19740–19748 advertises the calibration blowup and strict isotropic zCDP, plus complete finite-dimensional rate tests. Neither `theorem4_harmonic_power_law_blowup` nor `theorem4_power_law_iso_strict_zcdp` occurs in the witness type or proof (L19749–19812). The actual rotated conclusion is feasibility. The water-filling result retained is just the prior cap. The isotropic upper theorem supplies CMI feasibility, while its risk bound disappears. The concrete positive cutoff, isotropic lower bound, two distinct unit Gibbs candidates and the named polynomial release with privacy and distinct support are genuine improvements. The polynomial privacy conjunct cannot stand in for strict isotropic privacy.
2. **Theorem 3.** Compare Round‑1 L17302–17335 with L19623–19694. The latter advertises both pilot branches. It retains single-stage risk, both unit-model privacy certificates, scaling and the wide-model two-stage risk with one active mode. The proof checks eight bins and both thresholds locally. The previous unit-model two-stage risk conjunct and its `Or.inl` proof have disappeared. Single-stage risk uses a different effective budget. This is a regression in the test suite.
3. **Endpoint coverage.** The witnesses at L19487–19505 and L19532–19553 call `b = 1, n = 2` interior. It is a proper subset size, but the left endpoint of T611–621. The displayed dominance test is literally `F(1) ≤ max (F(1)) (F(2))`, provable by `le_max_left` for any function. The finite-group strict floor, active indirect RD comparison, strict cost gap and scalar identity-estimator lower bound remain meaningful.
4. **Peeling parameters.** L19716–19724 promises arbitrary positive tuning. The witness fixes both parameters at 1. This is a local documentation defect. The general support lemmas are stronger than the comment.

**Smallest repair.** Restore the skip-pilot conjunct alongside the active one. Use `b = 3/2` for the real endpoint test or `b = 2, n = 3` for an integer interior test. Relabel the singleton group. Either retain both rate inequalities, the blowup ratio and calibrated strict pair in dedicated tests, or narrow the witness inventory to what the types actually say. State the two unit tuning values or quantify them. No change to the privacy mechanism or universal rate formulas is indicated.

The other tests improved. L19434 tests two-step Rényi and KL bounds. L19456 keeps uniqueness, a strict competitor, the vector budget, quantified lower bound and admissible equality. L19592 exhibits score variation. L19699 keeps the full uniformly quantified excess bound. All six controls at L19818–19934 have substantive conclusions. They reject the zero law, identity release and unclipped Fisher mechanism, separate the zero allocation, compare both RD floors, and reject the zero kernel and a negative budget under bundled admissibility. They do not prove that every private estimator must use a pilot.

## Substantive repairs

### P1-1 closed · distinct sampling and the same private release

T1232–1262 requires sampling without replacement. L16934–17053 uses the complement of the image of the history as the Gibbs sample space, then maps by subtype projection. Its cardinality argument only needs `r < d`, even for a malformed history with duplicate entries. A selected singleton has empty preimage, and each remaining singleton has a strictly positive Gibbs weight. Assigning an old index score zero would fail this test.

L17055–17146 starts from the empty tuple, composes the conditional draw and appends it. The induction gives probability one to injective tuples. L17149–17194 fixes the same history on both datasets and charges each adaptive step η²/(2n₁²). L17296–17346 proves support for the actual pair after symmetrization. L17355–17437 proves `ProbZCDP` of that same `sparsePCAPolyMech`, with positive split sizes, 0 < k ≤ d, positive clipping parameters and budget. The first split uses n₁√(ρ/k), the second uses variance (2R²/n₂)²/ρ. Each costs ρ/2. The support theorem can include k = 0 without weakening the positive-k privacy statement. The release ends at the tuple and matrix. Eigenvector utility and sparse-PCA complexity are excluded.

### P1-2 closed · actual estimator vector

L6526–6535 returns strict floors, membership in [0,n) and the nonlinear sum bound on the supplied estimator, under Markov, coordinate L², positive budget and conditional CMI. L256 clips risk at the prior inside the effective-size formula. At L7130–7164 the posterior lower risks yield larger effective sizes by inverse antitonicity on positive inputs. Monotonicity of φ on the legal interval transfers the budget in the correct direction. L7170–7188 applies KKT and the clipped-risk identity to obtain the weighted corollary. This directly covers T200–211. No scalar-to-vector inference is needed.

### P1-3 closed in the declared finite-d scope · capped rates and calibration

* L17443–17491 implements the one-based spectral powers on `Fin d`. L17631 and L18448 assume finite d ≥ n^(1/β), n ≥ 1 and β > 1. L18448 treats every ρ > 0. Its positive lower constant and upper constant depend only on β. It bounds the local frontier on both sides by the capped rate and sandwiches the exact frontier between the local value and twice that value, with the separate prior cap. The proof splits at 2 and the statistical cutoff, including the two outer cases omitted in Round 1.
* L18678–18698 identifies the shared positive retained variance. Zero modes use the deterministic branch at L4200–4208. L18838 covers every k ≤ d and positive common variance satisfying actual Fisher CMI. The positive lower constant depends on α, β and a fixed upper budget bound ρ_max. The proof covers k = 0, the non-private floor, first mode, discarded tail when 2k ≤ d and geometric-mean argument when 2k > d. A bound uniform over unbounded ρ is not asserted. L19100 supplies the capped floor cutoff, legal allocation, CMI and matching upper rate. When k = 0 its variance sum is zero, but the allocation ignores that argument and equals the allocation for any positive dummy variance.
* These are allocation bounds for the truncated Gaussian family. L4257 identifies the shrinker's actual coordinate MSE. The lower theorem does not itself quantify over arbitrary decoders. My external Lean proof `everyDecoder` supplies that implication. The actual posterior risks are no larger than the Fisher shrinker's, so their effective sizes dominate the input allocation. Any strict improvement would strictly increase summed φ, contradicting the vector converse at a budget strictly between that sum and the exact channel cost. This also handles zero cost. The two rates and L17618 give the exponent separation for α > β. This is finite-dimensional rate control, without a Hilbert-space construction or a separate limit theorem.
* L19228–19334 proves both privacy and an actual risk inequality for the same clipped, projected kernel at ρ_eff = ρ/(4L_well). On retained modes uⱼ = 1/(λⱼη²) makes the preconditioning scale constant (L13326–13347). L14522–14563 supplies the general privacy and risk lemmas and L14719 recovers the original specialized risk theorem. The bound retains the explicit failure and Gaussian tail terms times Z_d. It is the calibration at T1373. It does not by itself choose B and β₀ to absorb those terms into the log-only asymptotic expression at T1187. L123–146 correctly excludes infinite d, the separate strict water-filling logarithmic corollary, compute heuristics, sparse-PCA utility and hardness, and numerical scripts. Read strict isotropic coverage as the finite-sample calibration.

### P2-1 closed · admissible Bayes equality

At L7192–7214 positivity of the attained MSE rules out a nonintegrable squared error via `integral_undef`. Adding back the L² parameter proves coordinate L² for every legal Fisher allocation. L7221–7255 gives both unbundled and bundled forms, with membership and equality for the same explicit pair. The objective uses a fixed prior. No minimax supremum is needed.

### P2-2 closed · rotation and calibration ratio

L16632–16869 establishes orthogonal invariance using the measurable equivalence, volume and spherical Gaussian pushforwards. L16789 rotates the conditioning law and held-out sample, and runs the kernel on the reassembled rotated data. L16876 accepts every square real U satisfying UᵀU = I, including reflections. Feasibility implies positive variance and the claimed lower bound, and the specified calibration is feasible. L16544–16625 handles the zero-noise obstruction. L19341 proves both sides of the (d/k)^(α+1) ratio with factors 1/(α+1) and α+1 for α > 0 and 1 ≤ k ≤ d. This compares the two calibrations in T1104–1111, not all mechanisms.

### P2-4 closed at the guarded interface

The raw definitions still admit the Round‑1 attacks. L2065–2076, L2124–2145, L2261–2267 and L7377–7386 document the domains. `AdmissibleCondCMI` bundles positive budget, Markov mass, the raw inequality and coordinate L². L8745 requires 1 ≤ b ≤ n and finite average group CMI in addition to Markov and L². It returns strict floors and half-open membership without zCDP. A bare real cost at a = n or a raw CMI inequality cannot certify admissibility. Reuse the guarded statements.

## Compile, integrity and independent trust checks

Ran from the Lean project root with Lean 4.37.0, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`.

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper16_Waterfilling.lean
```

**Exit 0, 0 errors, 0 warnings.** The [compiler transcript](/tmp/p16r2.vUSS1oxD/compile.log) has two informational ring_nf suggestions, 39 axiom printouts and the passing gate. No leanchecker. I stopped my first concurrent temporary build under heavy swap pressure and reran that build serially after the requested command succeeded. The [completed temporary build](/tmp/p16r2.vUSS1oxD/rebuild.log) used a byte-identical copy checked with cmp.

| Target SHA-256 | Digest |
|---|---|
| Before | `ebb491b08706f01476135441fd7eee25462f2f496a260566db10939bf4c189a7` |
| After | `ebb491b08706f01476135441fd7eee25462f2f496a260566db10939bf4c189a7` |

No existing Lean file, configuration, source or prior report was edited. I compared against the first 17,599 lines of the archived Round‑1 temporary source, matching its published hash `38544f783f44a8646e2601d44289c9a8d13395ddd6c85ff5b2ecda848937b8f2`. The diff shows no lost named source theorem, but the witness types changed. This is a semantic review of the changes, without a downstream compatibility guarantee for changed signatures like the new k ≤ d argument.

**Independent enumeration.** I imported the completed module with private declarations and enumerated the serialized ModuleData.constants array. The [ledger](/tmp/p16r2.vUSS1oxD/ledger.tsv) gives name, kind, unsafe, partial, implemented_by, extern and complete axiom set. SHA-256 `d665ce9b9226a10e4310360cc96df5e18c4db591370815931ce74ba263eb9437`. Private names use the temporary module prefix. The check rejects every flagged declaration with no exceptions.

| Check | Result |
|---|---|
| Distinct declarations | 1,141 = 967 theorems + 171 definitions + 1 inductive + 1 constructor + 1 recursor |
| Unsafe / partial / opaque / implemented_by / extern | 0 / 0 / 0 / 0 / 0, including generated helpers |
| Local axioms / forbidden transitive axioms | 0 / 0, including no sorryAx |
| Axiom sets | 14 empty, 310 propext only, 16 propext with Quot.sound, 801 all three including Classical.choice |
| End of file | Last local theorem L19925, namespace ends through L19938, axiom printouts L19940–19978, gate L19981–20044, then only newline bytes |
| Other symbols | Ten code-generation names in [extraConstNames](/tmp/p16r2.vUSS1oxD/Sweep.log) for unitScalarModel, insertBlock and insertAt, all boxed, reduced-argument or closed-value symbols outside the kernel declaration array |

**Independent dependency reconstruction.** To avoid relying solely on cached axiom lists for the audited module, I extracted the constants in every local type and definition or theorem body, including constructor links. Across 92,969 distinct source-dependency pairs and 2,667 external boundary names, I used Lean's axiom sets only at that external boundary and propagated unions to a fixed point. **All 1,141 reconstructed sets matched the ledger.** The same graph confirms the scalar converse uses the vector converse and the Theorem 4 witness reaches neither the blowup theorem nor the strict isotropic theorem, even transitively. This checks dependencies in the Lean environment, without independent kernel replay.

## Adversarial probes

The [final probes](/tmp/p16r2.vUSS1oxD/Checks.lean) compiled with exit 0, zero warnings and zero errors. All 14 [printed dependency sets](/tmp/p16r2.vUSS1oxD/Checks.log) contain only the allowed three axioms.

| Probe | Result |
|---|---|
| stepSupport, malformed | For arbitrary tuning, data and r < d, positive mass iff the candidate differs from every historical entry. Even with history (0,0) in dimension 3, 0 has zero mass and 2 has positive mass. |
| noCollision | At k = d = 2, n₁ = n₂ = 1, for every dataset, the actual symmetrized output has probability zero of equal indices. Probability mass comes from the same privacy theorem. |
| attack, endpoint, guardedDomain | Raw zero kernel passes at any real budget with zero risk. Both raw costs vanish at a = n = 1. Bundling rejects the kernel, nonpositive budgets, equality at the posterior floor and the illegal endpoint. |
| realAttainer, everyDecoder | Unit-budget admissible exact attainer with strict floor. For every legal Fisher allocation, no L² decoder of that channel beats its allocation risk, including zero allocation. |
| noNoiseless | All orthogonal matrices and all nonpositive variance arguments are ruled out for positive-budget rotated feasibility. |
| interiorDominance, realGroup | Real b = 3/2 at n = 2 and actual b = 8 at n = 16. The latter establishes finite CMI and strict floors with positive Fisher allocations. |
| outerCases | Replays d = 4, n = 16, α = 3, β = 2 at ρ = 1/1024 and 1, checking the sandwich upper comparison and prior cap. These have t*³ = 1/2 and 512 respectively. |
| strictActive | At the same dimension and sample size, β₀ = 1/4, B = 2 and ρ = 4L_well give effective budget 1. The calibrated cutoff is ≥ 1 and strict probability privacy applies. |
| replaySkip | The earlier skip-pilot risk test compiles unchanged apart from its name and import context. Its omission is repairable without revising the underlying bound. |

## Reproduction appendix

The temporary links may expire. From the project root, place the following four listings under their indicated filenames in a fresh temporary directory. Replace `AUDIT_DIR` in the two Lean sweep listings with that absolute directory. The scripts use only temporary outputs.

```bash
p=$(mktemp -d)
# Save the listings in "$p" and substitute AUDIT_DIR before proceeding.
cp DPTheory/Papers/Paper16_Waterfilling.lean "$p/Audit.lean"
cmp DPTheory/Papers/Paper16_Waterfilling.lean "$p/Audit.lean"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean -j4 -R "$p" -o "$p/Audit.olean" "$p/Audit.lean"
export LEAN_PATH="$p:$LEAN_PATH"
lean -j2 "$p/Sweep.lean"
lean -j2 "$p/Graph.lean"
python3 "$p/graph.py"
lean -j2 "$p/Checks.lean"
```

<details>
<summary>Sweep.lean</summary>

```lean
module
import all Audit
meta import Lean
meta import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some i := env.getModuleIdx? `Audit | throwError "module missing"
  let md := env.header.moduleData[i.toNat]!
  let mut names : NameSet := {}
  let mut records := #[]
  for ci in md.constants do
    let nm := ci.name
    if names.contains nm then throwError "duplicate {nm}"
    names := names.insert nm
    let kind := match ci with
      | .thmInfo _ => "thm"
      | .defnInfo _ => "def"
      | .ctorInfo _ => "ctor"
      | .inductInfo _ => "ind"
      | .recInfo _ => "rec"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quot"
    let ax ← liftCoreM (Lean.collectAxioms nm)
    let impl := (Compiler.getImplementedBy? env nm).isSome
    let ext := Lean.isExtern env nm
    records := records.push s!"{nm}\t{kind}\t{ci.isUnsafe}\t{ci.isPartial}\t{impl}\t{ext}\t{ax}"
    if ci.isUnsafe || ci.isPartial || impl || ext || kind == "axiom" || kind == "opaque" ||
      ax.any (fun a => !#[`propext,`Classical.choice,`Quot.sound].contains a) then
      throwError "failed {nm}: {ax}"
  IO.FS.writeFile "AUDIT_DIR/ledger.tsv" (String.intercalate "\n" records.toList ++ "\n")
  logInfo m!"checked {records.size}, compiler symbols {md.extraConstNames}"
```

</details>

<details>
<summary>Graph.lean</summary>

```lean
module
import all Audit
meta import Lean
meta import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some i := env.getModuleIdx? `Audit | throwError "absent"
  let md := env.header.moduleData[i.toNat]!
  let mut out := #[]
  let mut external : NameSet := {}
  for ci in md.constants do
    let mut ds := ci.type.getUsedConstants
    match ci with
    | .thmInfo v => ds := ds ++ v.value.getUsedConstants
    | .defnInfo v => ds := ds ++ v.value.getUsedConstants
    | .inductInfo v => ds := ds ++ v.ctors.toArray
    | .ctorInfo _ | .recInfo _ => pure ()
    | _ => throwError "unexpected kind {ci.name}"
    for d in ds do
      if (env.find? d).isNone then throwError "missing {d}"
      if env.getModuleIdxFor? d != some i then external := external.insert d
    out := out.push (String.intercalate "\t" ((ci.name :: ds.toList).map (fun n => toString n)))
  IO.FS.writeFile "AUDIT_DIR/edges.tsv" (String.intercalate "\n" out.toList)
  let mut deps := #[]
  for d in external.toArray do
    let ax ← liftCoreM (Lean.collectAxioms d)
    deps := deps.push s!"{d}\t{ax}"
  IO.FS.writeFile "AUDIT_DIR/external.tsv" (String.intercalate "\n" deps.toList)
  logInfo m!"Local nodes {out.size}, external nodes {deps.size}"
```

</details>

<details>
<summary>graph.py</summary>

```python
from pathlib import Path
p=Path(__file__).parent
def read(n):
    for line in (p/(n+'.tsv')).read_text().splitlines():
        yield line.split('\t')
def axes(s):
    return set(s[2:-1].split(', ')) if s!='#[]' else set()
expected={n:axes(row[-1]) for n,*row in read('ledger')}
deps={n:set(row) for n,*row in read('edges')}
seen={n:axes(s) for n,s in read('external')}
assert set(expected)==set(deps) and not seen.keys() & deps.keys()
seen.update({n:set() for n in deps})
while True:
    changed=False
    for n,ds in deps.items():
        new=set().union(*(seen[d] for d in ds))
        if new!=seen[n]:
            changed=True
            seen[n]=new
    if not changed: break
assert all(seen[n]==ax for n,ax in expected.items())
print('matched',len(expected),'edges',sum(map(len,deps.values())))
for name in ['witness_theorem4_unknown_basis','witness_theorem3_strict_zcdp','witness_propositions_1_and_2','theorem1_exact_converse']:
    root=next(n for n in deps if n.endswith('.'+name))
    stack=[root]
    used=set()
    while stack:
        n=stack.pop()
        if n not in used:
            used.add(n)
            stack.extend(deps[n] & deps.keys())
    print(name,sorted(n.split('.')[-1] for n in used if n.split('.')[-1].startswith(('theorem4_','theorem3_part2','theorem1_distortion','proposition1_endpoint'))))
```

</details>

<details>
<summary>Checks.lean</summary>

```lean
import Audit
open MeasureTheory ProbabilityTheory InformationTheory DPTheory DPTheory.Paper16
open DPTheory.Paper16.SpectralModel DPTheory.Paper16.CompiledWitnesses
open scoped ENNReal NNReal

theorem stepSupport {d n r : ℕ} (h : r < d) (B η : ℝ)
    (D : Fin n → Fin d → ℝ) (S : Fin r → Fin d) (j : Fin d) :
    0 < sparsePCAPeelStepKernel h B η (D,S) {j} ↔ ∀ i, S i ≠ j := by
  constructor
  · intro hp i heq
    have hz := sparsePCAPeelStepKernel_apply_mem_history h B η D S
      (j := j) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq⟩)
    exact (ne_of_gt hp) hz
  · intro hmiss
    apply sparsePCAPeelStepKernel_apply_notMem_history_pos
    intro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact hmiss i hi

theorem malformed (D : Fin 1 → Fin 3 → ℝ) :
    let S : Fin 2 → Fin 3 := fun _ => 0
    sparsePCAPeelStepKernel (by decide : 2 < 3) 1 1 (D,S) {0} = 0 ∧
    0 < sparsePCAPeelStepKernel (by decide : 2 < 3) 1 1 (D,S) {2} := by
  intro S
  refine ⟨sparsePCAPeelStepKernel_apply_mem_history (by decide : 2 < 3) 1 1 D S (j := 0)
    (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩), ?_⟩
  exact (stepSupport (by decide : 2 < 3) 1 1 D S 2).mpr (by intro i; exact (by decide : (0 : Fin 3) ≠ 2))

theorem noCollision (D : Fin (1+1) → Fin 2 → ℝ) :
    sparsePCAPolyMech (n₁ := 1) (n₂ := 1) (k := 2) le_rfl 1 1 1 D
      {q | q.1 0 = q.1 1} = 0 := by
  let μ := sparsePCAPolyMech (n₁ := 1) (n₂ := 1) (k := 2) le_rfl 1 1 1 D
  have : IsProbabilityMeasure μ :=
    (theorem4_sparsePCA_poly_probZCDP (d := 2) (n₁ := 1) (n₂ := 1) (k := 2)
      (by decide) (by decide) (by decide) le_rfl zero_lt_one zero_lt_one zero_lt_one).1 D
  let G := {q : (Fin 2 → Fin 2) × (Fin 2 → Fin 2 → ℝ) | Function.Injective q.1}
  have hg : MeasurableSet G :=
    measurable_fst (t := {s : Fin 2 → Fin 2 | Function.Injective s}) MeasurableSet.of_discrete
  have hone : μ G = 1 :=
    theorem4_sparsePCA_poly_distinct_support (n₁ := 1) (n₂ := 1) le_rfl 1 1 1 D
  have hz : μ Gᶜ = 0 := by
    rw [measure_compl hg (measure_ne_top _ _), measure_univ, hone, tsub_self]
  refine measure_mono_null ?_ hz
  intro q he hinj
  change Function.Injective q.1 at hinj
  exact (by decide : (0 : Fin 2) ≠ 1) (hinj he)

abbrev Data1 := Fin 1 → Fin 1 → ℝ
theorem attack (ρ : ℝ) :
    unitModel1D.InAvgCondCMI (0 : Kernel Data1 ℝ) ρ ∧
    unitModel1D.estimatorWeightedRisk (0 : Kernel Data1 ℝ) (fun _ _ => 0) = 0 ∧
    ¬ unitModel1D.AdmissibleCondCMI (0 : Kernel Data1 ℝ) (fun _ _ => 0) ρ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [InAvgCondCMI, condLOOCMI, condMI, Kernel.comap_zero]
  · simp [estimatorWeightedRisk, estimatorCoordRisk, jointLaw]
  · intro h
    have ht := (h.2.1.isProbabilityMeasure (fun _ _ => 0)).measure_univ
    simp at ht

theorem guardedDomain {K : Kernel Data1 ℝ} {e : ℝ → Fin 1 → ℝ} {ρ : ℝ}
    (h : unitModel1D.AdmissibleCondCMI K e ρ) :
    ¬ ρ ≤ 0 ∧ unitModel1D.estimatorCoordRisk K e 0 ≠ unitModel1D.postVar 1 0 ∧
      unitModel1D.effSampleSize 0 (unitModel1D.estimatorCoordRisk K e 0) ≠ 1 := by
  have := h.2.1
  obtain ⟨hgt,hm,_⟩ := unitModel1D.theorem1_distortion_vector_converse K e h.2.2.2 h.1 h.2.2.1
  exact ⟨not_le.mpr h.1, (hgt 0).ne', by simpa using (hm 0).2.ne⟩

theorem endpoint : phiCost 1 1 = 0 ∧ unitModel1D.groupCost 1 0 1 = 0 ∧
    unitModel1D.effSampleSize 0 (unitModel1D.postVar 1 0) = 1 ∧
    (1 : ℝ) ∉ Set.Ico (0 : ℝ) 1 := by
  norm_num [phiCost, groupCost, unitModel1D, postVar, effSampleSize]

theorem realAttainer :
    ∃ (K : Kernel Data1 (Fin 1 → ℝ)) (e : (Fin 1 → ℝ) → Fin 1 → ℝ),
      unitModel1D.AdmissibleCondCMI K e 1 ∧
      unitModel1D.estimatorWeightedRisk K e = unitModel1D.exactFrontier 1 zero_lt_one ∧
      unitModel1D.postVar 1 0 < unitModel1D.estimatorCoordRisk K e 0 := by
  let a := unitModel1D.exactOptAlloc 1 zero_lt_one
  obtain ⟨ha, he⟩ := (unitModel1D.theorem1_exact_infimum_admissible (ρ := 1) zero_lt_one).2
  exact ⟨unitModel1D.fisherGaussianKernel a, unitModel1D.fisherBayesEstimator a, ha, he, (unitModel1D.theorem1_distortion_vector_converse (unitModel1D.fisherGaussianKernel a) (unitModel1D.fisherBayesEstimator a)
    ha.2.2.2 ha.1 ha.2.2.1).1 0⟩

theorem noNoiseless {d n : ℕ} (M : SpectralModel d n)
    (U : Matrix (Fin d) (Fin d) ℝ) (hU : U.transpose * U = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (v : ℝ) (hv : v ≤ 0) :
    ¬ M.RotatedInAvgCondCMI U hU (M.sphericalGaussianKernel v) ρ :=
  fun hc => (not_lt.mpr hv) (((M.theorem4_harmonic_mean_collapse_rotated U hU hρ).1 hc).1)

theorem interiorDominance :
    anisoModel2D.normalizedGroupBound (fun _ => 1/2) (3/2) ≤
      max (anisoModel2D.normalizedGroupBound (fun _ => 1/2) 1)
          (anisoModel2D.normalizedGroupBound (fun _ => 1/2) 2) := by
  simpa using anisoModel2D.proposition1_endpoint_dominance (a := fun _ => 1/2)
    (fun _ => by norm_num) (fun _ => by norm_num) (b := 3/2) (by norm_num) (by norm_num)

#print axioms stepSupport
#print axioms malformed
#print axioms noCollision
#print axioms attack
#print axioms guardedDomain
#print axioms endpoint
#print axioms realAttainer
#print axioms noNoiseless
#print axioms interiorDominance
set_option maxHeartbeats 800000 in
theorem everyDecoder {d n : ℕ} (M : SpectralModel d n) (a : Fin d → ℝ)
    (ha : ∀ j, a j ∈ Set.Ico (0 : ℝ) (n : ℝ))
    (e : (Fin d → ℝ) → Fin d → ℝ)
    (he : ∀ j, MemLp (fun ω => e ω.2 j) 2 (M.jointLaw (M.fisherGaussianKernel a))) :
    M.weightedRisk a ≤ M.estimatorWeightedRisk (M.fisherGaussianKernel a) e := by
  let K := M.fisherGaussianKernel a
  let r := fun j => M.estimatorCoordRisk K (M.bayesEstimator K) j
  let b := fun j => M.effSampleSize j (r j)
  have hc : ∀ j, r j ≤ M.coordRisk j (a j) := by
    intro j
    rw [← M.theorem1_attainability_mse ha j]
    exact (M.bayesEstimator_risk_identities K j (θhat := M.fisherBayesEstimator a)
      (M.fisherBayesEstimator_memLp a ha j)).1
  have hd : ∀ j, 0 < r j := fun j => (M.postVar_pos n j).trans_le
    (M.bayesEstimator_risk_identities K j (θhat := e) (he j)).2.2.2.1
  have hge : ∀ j, a j ≤ b j := by
    intro j
    have hh := inv_anti₀ (lt_min (hd j) (M.htauSq j)) ((min_le_left _ _).trans (hc j))
    rw [coordRisk, inv_inv] at hh
    unfold b effSampleSize
    rw [le_div_iff₀ (M.hlam j), mul_comm]
    linarith
  let A := ∑ j, phiCost n (a j)
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => phiCost_nonneg M.hn (ha j).1 (ha j).2
  have hbudget (x : ℝ) (hx : A < x) :
      (∀ j, b j ∈ Set.Ico 0 (n : ℝ)) ∧ ∑ j, phiCost n (b j) ≤ x := by
    have hm : M.InAvgCondCMI K x := by
      unfold InAvgCondCMI K
      simp_rw [M.theorem1_attainability_cmi ha]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg n))
    exact (M.theorem1_distortion_vector_converse K (M.bayesEstimator K)
      (fun j => (M.bayesEstimator_memLp_and_orthog K j).1) (hA.trans_lt hx) hm).2
  have hb := (hbudget (A+1) (by linarith)).1
  have heq : ∀ j, a j = b j := by
    intro i
    by_contra hne
    have hlt : A < ∑ j, phiCost n (b j) := Finset.sum_lt_sum
      (fun j _ => (phiCost_strictMonoOn M.hn).monotoneOn (ha j) (hb j) (hge j))
      ⟨i, Finset.mem_univ _, phiCost_strictMonoOn M.hn (ha i) (hb i) (lt_of_le_of_ne (hge i) hne)⟩
    obtain ⟨x,hx,hy⟩ := exists_between hlt
    exact hy.not_ge (hbudget x hx).2
  unfold weightedRisk estimatorWeightedRisk
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (M.hw j).le
  rw [heq j, show b j = M.effSampleSize j (r j) from rfl, M.coordRisk_effSampleSize]
  exact (min_le_left _ _).trans (M.bayesEstimator_risk_identities K j (θhat := e) (he j)).1
#print axioms everyDecoder
lemma dim16 : ((16 : ℕ) : ℝ) ^ (1 / (2 : ℝ)) = ((4 : ℕ) : ℝ) := by
  push_cast
  rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

noncomputable def pl := powerLawModel 4 16 (by decide) (by decide) 3 2
theorem outerCases :
    ∀ ρ ∈ ({1 / 1024, 1} : Set ℝ), ∃ hρ : 0 < ρ,
      pl.exactFrontier ρ hρ ≤ 2 * pl.locFrontier ρ hρ ∧
      pl.exactFrontier ρ hρ ≤ powerLawZeta 4 2 := by
  intro ρ hρ
  have hp : 0 < ρ := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hρ
    rcases hρ with rfl|rfl <;> norm_num
  have h := theorem4_power_law_wf_all_regimes (d := 4) (n := 16) (by decide) (by decide)
    (α := 3) (β := 2) (by norm_num) hp dim16.le
  exact ⟨hp, h.2.2.2.1,h.2.2.2.2.2⟩

theorem realGroup :
    let a : Fin 4 → ℝ := fun _ => 1/2
    let K := pl.fisherGaussianKernel a
    pl.avgGroupCMI K 8 ≠ ⊤ ∧ ∀ j, pl.postVar 16 j < pl.estimatorCoordRisk K (pl.fisherBayesEstimator a) j := by
  intro a K
  have ha : ∀ j, a j ∈ Set.Ico (0 : ℝ) (16 : ℝ) := fun j => by norm_num [a]
  have hfin : pl.avgGroupCMI K 8 ≠ ⊤ := by
    rw [pl.theorem2_avg_group_cmi_attainability a ha (by decide : 1 ≤ 8) (by decide)]
    exact ENNReal.ofReal_ne_top
  exact ⟨hfin,(pl.theorem2_finite_group_cmi_strict_floor K (pl.fisherBayesEstimator a)
    (pl.fisherBayesEstimator_memLp a ha) (by decide : 1 ≤ 8) (by decide) hfin).1⟩

theorem strictActive :
    let L := wellClipFactor 16 (1/4)
    let ρ := 4 * L
    let k := min 4 ⌊(((16 : ℕ) : ℝ) * Real.sqrt (wellEffBudget 16 ρ (1/4))) ^ (2 / ((3 : ℝ) + 2))⌋₊
    let v := (2 * L / (((16 : ℕ) : ℝ) ^ 2 * ρ)) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => j.1 < k), ((j.1 + 1 : ℕ) : ℝ) ^ (3 : ℝ)
    let u : Fin 4 → ℝ := fun j => if j.1 < k then (pl.lam j * v)⁻¹ else 0
    1 ≤ k ∧ ProbZCDP (fun D => pl.wellLocalizedAllocKernel u ρ 2 D) HammingAdj ρ := by
  intro L ρ k v u
  have hp : 0 < L := wellClipFactor_pos (by decide) (by norm_num) (by norm_num)
  have hr : 0 < ρ := mul_pos (by norm_num) hp
  have he : wellEffBudget 16 ρ (1/4) = 1 := div_self hr.ne'
  constructor
  · dsimp [k]
    rw [he]
    apply le_min (by decide)
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  · exact (theorem4_power_law_iso_strict_zcdp (d := 4) (n := 16) (by decide) (by decide)
      (α := 3) (β := 2) (β₀ := 1/4) (B := 2) (by norm_num) (by norm_num) hr
      (by norm_num) (by norm_num) le_rfl dim16.le).1

#print axioms outerCases
#print axioms realGroup
#print axioms strictActive
theorem replaySkip :
    let hρ : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
    let hβ₀ : (0 : ℝ) < (1 / 4 : ℝ) := by norm_num
    let hβ₀1 : (1 / 4 : ℝ) < 1 := by norm_num
    ProbZCDP (fun D => unitModel1D.wellLocalizedKernel hρ hβ₀ hβ₀1 2 D) HammingAdj (1 / 2 : ℝ) ∧
    unitModel1D.estimatorWeightedRisk (unitModel1D.wellLocalizedKernel hρ hβ₀ hβ₀1 2) id ≤
      unitModel1D.locFrontier (wellEffBudget 1 (1 / 2) (1 / 4))
        (wellEffBudget_pos unitModel1D.n_pos hρ hβ₀ hβ₀1) + unitModel1D.nonDPRisk +
        (4 * (2 : ℝ) ^ 2 * (1 / 4 : ℝ) + 8 * (2 * stdNormalPDF 2 + (1 - stdNormalCDF 2))) *
          ∑ j : Fin 1, unitModel1D.w j * unitModel1D.tauSq j ∧
    ProbZCDP (fun D => unitModel1D.twoStageKernel hρ hβ₀ hβ₀1 2 D) HammingAdj (1 / 2 : ℝ) ∧
    unitModel1D.locFrontier ((1 / 2 : ℝ) / 2) (by norm_num) ≤ 2 * unitModel1D.locFrontier (1 / 2) hρ ∧
    unitModel1D.estimatorWeightedRisk (unitModel1D.twoStageKernel hρ hβ₀ hβ₀1 2) id ≤
      unitModel1D.locFrontier (twoStageEffBudget 1 (1 / 2) (1 / 4))
        (twoStageEffBudget_pos unitModel1D.n_pos hρ hβ₀ hβ₀1) + unitModel1D.nonDPRisk +
        (4 * (2 : ℝ) ^ 2 * (0 + 1 / 4 : ℝ) + 8 * (2 * stdNormalPDF 2 + (1 - stdNormalCDF 2))) *
          ∑ j : Fin 1, unitModel1D.w j * unitModel1D.tauSq j := by
  intro hρ hβ₀ hβ₀1
  have hwell : ∀ j : Fin 1, 0 < unitModel1D.locOptAlloc (wellEffBudget 1 (1 / 2) (1 / 4))
      (wellEffBudget_pos unitModel1D.n_pos hρ hβ₀ hβ₀1) j → unitModel1D.tauSq j ≤ (unitModel1D.lam j)⁻¹ := by
    intro j _; simp [unitModel1D]
  have hcard0 : (unitModel1D.wideActiveSet hρ hβ₀ hβ₀1).card = 0 := by
    rw [Finset.card_eq_zero]
    unfold SpectralModel.wideActiveSet
    rw [Finset.filter_eq_empty_iff]
    intro j _ h; simp [unitModel1D] at h
  have hp1 := unitModel1D.theorem3_part1_probZCDP hρ hβ₀ hβ₀1 2
  have hr1 := unitModel1D.theorem3_part1_risk_bound hρ hβ₀ hβ₀1 (B := 2) le_rfl hwell
  have hp2 := unitModel1D.theorem3_part2_probZCDP hρ hβ₀ hβ₀1 2
  have hsc := unitModel1D.locFrontier_scaling_le (ρ := 1 / 2) (c := 2) hρ (by norm_num)
  have hr2 := unitModel1D.theorem3_part2_risk_bound (ρ := 1 / 2) (β₀ := 1 / 4) (β₁ := 1 / 4) (B := 2)
    hρ hβ₀ (by norm_num) (by norm_num) (by norm_num) le_rfl (Or.inl hcard0)
  simp only [hcard0, ↓reduceIte] at hr2
  exact ⟨hp1, hr1, hp2, hsc, hr2⟩
#print axioms replaySkip
```

</details>
