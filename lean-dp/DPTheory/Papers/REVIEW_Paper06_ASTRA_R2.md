# Paper 06 · Hostile Round-2 Lean 4 audit

**MINOR REVISION.** Both P0 findings are closed. The adaptive privacy and conditional empirical utility proofs concern the same execution. No zero-probability bypass survived. Seven findings close at the requested scope. Finding 4 has one residual P2 issue. The PAC reduction now works for the concrete learner, but its displayed VC sample threshold is logically redundant. Connect that threshold to a uniform external VC statement or narrow the sample-size claim. No new P0 or P1 regression found.

## Mechanical checks

Lean 4.37.0. The requested command exited **0**, with **0 errors and 0 warnings**. Output comprised axiom diagnostics and the final pass message. I did not run leanchecker. I wrote only this report in the project. All instrumentation, compiled probe artifacts and logs were under `/tmp/`.

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper06_Halfspaces.lean
```

```text
SHA-256
before  4354f83d37d316b40e847b3cc4e96f13e6e6583f1a126f3b33d4bf83369362f7
after   4354f83d37d316b40e847b3cc4e96f13e6e6583f1a126f3b33d4bf83369362f7
TeX     9a60f64f6f364fe344f5d1c724c6833e50d5f58e3d9c210be8d7160d9023fff3
```

I appended an independent traversal to a temporary byte copy, after the original gate. It enumerated the local environment without a namespace filter or exemptions, checked metadata and collected transitive dependencies with Lean.collectAxioms. I parsed every row, rejecting duplicates, unexpected kinds, safety flags, overrides and unapproved axiom names. This is an independent enumeration using Lean’s dependency collector. The original gate begins at L9295–9296 and its final log is the last command at EOF L9359. No subsequent declaration exists. A comment/string-stripped scan found the gate and its test of the `.partial` enum, no user escape commands, sorry, admit or native_decide.

| Local constants | Count | Exact axiom set | Count |
|---|---:|---|---:|
| Theorems | 551 | None | 14 |
| Definitions | 171 | propext | 68 |
| Inductives | 2 | Quot.sound | 1 |
| Constructors | 2 | propext, Quot.sound | 2 |
| Recursors | 2 | propext, Classical.choice, Quot.sound | 643 |
| **Distinct** | **728** | **Total** | **728** |

**Zero** axiom, opaque, unsafe, partial, extern or implemented_by entries, including generated helpers. Both ctorIdx definitions are safe. The inventory includes 164 private names and the three public helpers outside DPTheory.Paper06. The temporary module name R2 appears in private names. The full inventory and probes follow the findings.

## Finding-by-finding review

L denotes lines of [Paper06_Halfspaces.lean](Paper06_Halfspaces.lean) and T lines of [prob06_book.tex](../../sources/prob06_book.tex). The baseline is the [Round-1 report](REVIEW_Paper06_ASTRA.md), especially its acceptance criterion at the end of Section 5. I evaluated the stated conditional results separately from the stronger results in the paper.

### 1 · P0 · Closed — outer feedback and privacy

T306–331 and T339–374. The fixed schedule survives as a helper. It is absent from the critical path of `theorem1_alg1_adaptive_privacy` (L5461–5484).

* L4517–4683 proves the squared Frobenius Lipschitz bound in mixed eigenbases. With the 3/2-Lipschitz clipped inverse square root, symmetrization and flattening, this gives continuity and `measurable_symRescalingFlat`. No measurable selection of eigenvectors or common eigenbasis is assumed.
* L4703–4721 and L4835–4868 start at I, freeze a stopped state, test H first with equality accepted, then abort at or below the Z threshold. Continuation right-multiplies B by the spectral factor of sym(W₀)/Z + τI. Exhaustion retains ⊥. L5014–5104 feeds the prefix basis to all four queries. The inner point uses only the first k noisy gradients.
* L5132–5246 builds a Dirac empty prefix, appends Gaussian releases by conditional kernel products and appends the round by snoc. The output kernel maps this law through the first-stop decoder. Padding draws unused accesses, including after stopping. The result is literally about that padded transcript and its decoded output. A separate variable-length transcript is unnecessary for the stated output law.
* L2254–2274 and L5252–5450 use sensitivities 2/n, 1/n, 1/n, 2/n with budget shares 3/8, 1/8, 1/8, 3/8, dividing the first across K. Gaussian likelihood ratios and joint measurability are supplied internally (e.g. L1869–1913). The induction charges r times the round budget. At R the conclusion gives transcript and output ProbZCDP and output ProbApproxDP. Only parameter conditions remain, including n,K,R positive. No data promise, density oracle, concentration, or utility premise enters privacy.

### 2 · P0 · Closed for conditional utility — same execution

T608–621 and T645–755. L5497, L6041–6100 instantiate the ceilings, γ, ρ/R and the explicit threshold 1300 D √R M₀ / ((α/4) √ρ). L6102–6230 reconstruct the actual prefix, noises and Hermitian matrix error. `alg1RoundTrajectory` proves both projected updates by adding the recovered gradient noise back to the query. No arbitrary trace or selector remains.

L6233–6265 separates quadratic noise, weighted vector noise, the predictable pre-update z inner product, both scalar noises in one event, and symmetrized matrix norm. L6269–6396 applies the deterministic Table 2 bounds. L6435–6469 requires a nonzero-row sample with an inscribed ball, the parameter ranges, threshold and five marginal failure bounds for each round of this very transcript. These external bounds are weaker than conditional-on-history bounds and suffice for the union bound. They are **assumed**, including the statistical identification of these residuals with the needed tails.

L6480–6547 obtains 5Rβ₀ = β/2. L6548–6744 uses basis invertibility, Lemma 3, the strict mass margin ruling out abort, stop persistence and the actual next basis. The volume contradiction uses 2/exp(3/8) > 1.35, so ceiling equality is safe. The map preimage of empirical failure lies inside the bad event. The conclusion concerns the first returned output, with ⊥, zero and error ≥ α/4 all counted as failures. No independence of outer rounds is needed. The separate absolute-violation and cost lemmas remain deterministic reductions (L6748 and L7270).

### 3 · P1 · Closed — probability and failure semantics

L5205–5246 supplies Markov kernels and the map equality. The Part 1 law is fixed by the specification. L6875–6896 uses a probability distribution to construct a product sample and joint probability law. Both PAC applications require positive n and the paper ranges. Even the generic transfer L6921–6934 requires probability instances for both measures. The old zero-mass attack cannot supply them. L8939–8979 rejects zero mass and tests constant abort, empirical zero output and PAC abort. Population zero output has loss one by L6861.

L6410 and L6985 prove measurability of the empirical failure sets. The tail, existential VC and final population inequalities can be read as outer-measure bounds. In particular L7178–7191 uses the safe inequality for a preimage under the first marginal. No unjustified equality for a possibly nonmeasurable existential event is needed. An outer failure bound yields a measurable success subset of the required mass by complementing a measurable hull. A standalone measurability theorem for population error as a function of w would make the interpretation more explicit.

### 4 · P1 · Learner connected, VC sample-size issue remains

T145–160, T622–643, T757–765. L6778–6896 uses Bool signs, signed affine lifting, ties counted as errors, actual distributional error, loss one for ⊥, IID samples and the decoded kernel pulled back along the lift. L7096–7206 obtains the ball almost surely using the separator, applies Part 1 sample by sample, integrates the conditional failure bound, pulls back the VC event and adds β/2 twice. There is no free error function or assumed joint learner guarantee.

**Residual P2.** At L7048, L7061 and L7082–7085, `C_VC : ℝ` is unrestricted, `_hn_vc` is unused and `hVC` supplies the exact exceptional-set bound for this n independently. L7213–7264 forwards the same arguments. The probe specializes both declarations to `C_VC := 0` and solves the entire VC numerical premise by simplification. Both statistical premises remain. This neither bypasses the private sample threshold nor proves a false PAC guarantee. It shows the displayed VC condition provides no information about when the assumed VC bound holds. For a conditional sample theorem, take an external uniform VC result for one fixed positive universal constant and all qualifying n, then apply it to the supplied threshold. Alternatively remove the redundant parameter and describe only transfer conditional on the fixed-n VC event. Positivity alone would still allow tailoring a tiny constant to n.

**Scope.** The Boolean corollary specializes U = 1 and proves the correct log identity. Its support condition is the whole real box with a bounded margin-one separator, which covers Boolean inputs with that witness. Neither integrality nor Boolean coordinates are enforced. The witness is real and supplied, as allowed by the explicit exclusion at L63. The word “ONLY” at L53 obscures this separate assumption for a reduction from mere realizability. No asymptotic simplification of the PAC sample rate is proved. Privacy in L7090–7094 and L7254–7257 is stated on homogeneous rows. The joint law itself includes the private sample and is never claimed private. A short adjacency argument transfers both predicates to the actual labeled learner, as checked below.

### 5 · P1 · Closed at the requested matrix level, with explicit scope limits

* L7685–7689 bounds every vector and requires a positive lower bound. L8048–8272 inducts on finite stored matrices from I, assuming fallback or closeness to an orthogonal clipped factor, a normalized entry, the stored update and an absolute rounding bound. It derives factor bounds, a condition-number certificate ≤ 3.2ʳ < 2²ᴿ, invertibility of the scaled product and relative error ≤ 2⁻⁴²/D. The exported lower bound is non-strict 1/3, with stronger slack internally. The scalar recurrence is no longer an input.
* L8274–8359 uses row proximity, unit-ball constraints, invertibility and total halting error ≤ α_emp/8. It gives a nonzero returned Bᵣū and original-row error ≤ (14/15)α_emp < α_emp.
* L7959–8046 conjugates the linear map to EuclideanSpace ℝ (Fin D), preserves its determinant and scales Haar volume by the dimension-dependent factor. L8361–8404 and L8610–8796 transport the actual unit-ball cone through L, (I+Δ_eig)⁻¹ and (I+Δᵣ)⁻¹ in order. The positive power-of-two normalization does not change cone membership. The factors 1.3565, 0.9970 and 1−3·2⁻⁴² give the asserted cross-multiplied ≥ 1.352 and ≥ 1.35 bounds.

**Boundary relative to T897–921.** L8361 assumes positive mass, ‖p‖/Z < γ, the Loewner sandwich and both perturbation bounds. It has no noisy mass guard, nonhalting hypothesis or fallback flag. It cannot itself establish no abort, fallback avoidance or formation of those inputs from bit-model noise and precision. It states a non-strict volume inequality even for empty cones, not the paper’s strict ratio on realizable instances. The narrower matrix claim at L54 is supportable. Keep these limits explicit wherever the full Lemma 4 is described. The bit-model implementation and discrete privacy proof remain outside this result.

### 6–8 · P2 · Closed

6. L1305–1325 proves ε²/(8 log(1/δ)) ≤ ρ on the full T185–191 range. The inversion and log(1/δ) ≥ 1−δ > 1/2 give 2ε ≤ 4 log(1/δ). No ε ≤ log(1/δ) premise remains.
7. L9021–9036 names the actual D=2, n=10, K=R=2 transcript and output in all three predicates. L9045–9141 separately varies zero versus diag(1,0) on continuing histories with row (1,1), and proves distinct bases and next gradient means. These are pointwise checks of feedback. They do not claim Gaussian atoms at those exact histories.
8. L58–59 explicitly identifies T1083. The printed 1.9970/1.4722 falls below 1.3565. L7599–7608 and the first transport use exp(99/256) < 1.47216 and 1.9970/1.47216 > 1.3565. The corrected lower bound survives both perturbations.

## Adversarial probes and reproduction

The final probe file elaborated with exit 0. I checked the residual types printed by `trace_state` for both PAC applications. The examples returning True test elaboration of specific proof terms and failure of instance synthesis. They make no claim to discharge the remaining statistical premises.

* For arbitrary specs and data, Lean proves total mass one for transcript, output and joint law. Zero laws on Unit and labeled examples fail probability-instance synthesis. The Dirac test specializes all three never-halting rejections to α = β = 1/4. The actual error cannot equal −42. Both ⊥ and the zero vector have population loss one.
* An arbitrary post-stop round leaves the full state unchanged. At H = 1, α_emp = 1/16 and Z = 1/128 the guard aborts at equality, before inversion. The budget theorem specializes at ε = 1, δ = 0.49, outside the old restricted range.
* Both PAC partial applications accept zero VC constant. Their residual types still ask for E₁ through E₅ and the IID exceptional-set inequality. Separately, a direct proof that lifting cannot increase the set of differing indices transfers both privacy predicates to labeled inputs.
* **Empty-cone stress test.** I instantiated `lemma4_part3_perturbed_cone_volume_growth` with opposing rows ±e₁, B = I, D = n = 2, γ = 1/16, exact rows, unit weights, H equal to the normalized second moment and both errors zero. All premises elaborate. Every basis gives empty feasible preimage and zero volume. The 1.352 inequality simplifies to a tautology. This is legitimate for the stated multiplicative bound. Part 1’s positive-radius inscribed ball rules out this example.

To reproduce from the Lean project root, copy the target to a fresh temporary directory as `R2.lean`, append the traversal below and save the probe block there as `All.lean`. With `t` set to that directory, run the following commands. The temporary module is byte-identical through the target’s EOF.

```bash
lake env lean --root="$t" -o "$t/R2.olean" "$t/R2.lean" > "$t/sweep.log"
LEAN_PATH="$t:$(lake env printenv LEAN_PATH)" lean -j2 "$t/All.lean"
```

<details>
<summary>Independent traversal and inventory checks</summary>

```lean
open Lean Elab Command in
run_cmd do
  let e ← getEnv
  for (n, ci) in e.constants.map₂.toList do
    let deps ← liftCoreM (Lean.collectAxioms n)
    let k := match ci with
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "def"
      | .thmInfo _ => "thm"
      | .inductInfo _ => "ind"
      | .ctorInfo _ => "ctor"
      | .recInfo _ => "rec"
      | .quotInfo _ => "quot"
    let impl := (Lean.Compiler.getImplementedBy? e n).getD Name.anonymous
    logInfo m!"R2ROW|{n.toString}|{k}|{ci.isUnsafe}|{ci.isPartial}|{Lean.isExtern e n}|{impl.toString}|{deps.toList.map Name.toString}"
```

Run this parser from the temporary directory after the sweep.

```python
from collections import Counter
import re, pathlib, hashlib
s=pathlib.Path('sweep.log').read_text()
rows={}
for line in s.split('R2ROW|')[1:]:
 line=''.join(line.splitlines()).strip()
 n,k,u,p,e,i,ax=[x.strip() for x in line.split('|')]
 assert n not in rows,n
 assert k in ('thm','def','ind','ctor','rec'),(n,k)
 assert u==p==e=='false' and i=='[anonymous]',(n,u,p,e,i)
 a=set(re.findall(r'[\w.]+',ax))
 assert not a-{'propext','Quot.sound','Classical.choice'},(n,a)
 rows[n]=(k,','.join(sorted(a)) or 'none')
print(Counter(k for k,a in rows.values()),Counter(a for k,a in rows.values()),len(rows))
assert len(rows)==728
data=''.join(f'{k} {a} {n}\n' for n,(k,a) in sorted(rows.items()))
print(hashlib.sha256(data.encode()).hexdigest())
pathlib.Path('inventory').write_text(data)
```

</details>

<details>
<summary>Lean probes</summary>

```lean
import R2
open DPTheory DPTheory.Paper06 MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
set_option maxHeartbeats 1500000

example {d n K R : ℕ} (sp : Alg1PrivacySpec (d+1) n K R)
    (a t : ℝ) (S : Fin n → Fin (d+1) → ℝ)
    (P : Measure (LabeledEx d)) [IsProbabilityMeasure P] :
    alg1AdaptiveTranscript sp a t R S univ = 1 ∧
    alg1AdaptiveOutput sp a t R S univ = 1 ∧
    alg1PACJointLaw P sp a t univ = 1 := by
  unfold alg1AdaptiveTranscript alg1AdaptiveOutput
  exact ⟨measure_univ, measure_univ, measure_univ⟩

example : True := by
  fail_if_success have := (inferInstance : IsProbabilityMeasure (0 : Measure (LabeledEx 1)))
  fail_if_success have := (inferInstance : IsProbabilityMeasure (0 : Measure Unit))
  trivial

example {d : ℕ} (P : Measure (LabeledEx d)) [IsProbabilityMeasure P]
    (w : Fin (d+1) → ℝ) :
    popErr P w ≠ -42 ∧ outputPopErr P (.inr 0) = 1 ∧ outputPopErr P (.inl ()) = 1 :=
  ⟨by linarith [popErr_nonneg P w], popErr_zero P, rfl⟩

example (S : Fin 1 → Fin 2 → ℝ) (P : Measure (LabeledEx 1)) [IsProbabilityMeasure P] : True := by
  have bad := never_halting_fails_prob_utility (Measure.dirac ()) (α := 1/4) (β := 1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) S P
  have h := bad.1
  have i := bad.2.1
  have j := bad.2.2
  trivial

example {D K : ℕ} (γ a t : ℝ) (b : Fin (D*D) → ℝ) (o : Alg1Output D)
    (r : RoundTranscript D K) :
    alg1StateStep γ a t (b,true,o) r = (b,true,o) := by simp [alg1StateStep]

example (b : Fin (2*2) → ℝ) :
    alg1StateStep (1/16) (1/16) (1/32) (b,false,.inl ())
      (((fun _ : Fin 1 => 0,1),1/128),0) = (b,true,.inl ()) := by
  norm_num [alg1StateStep]

example : (1:ℝ)^2 / (8 * Real.log (1 / (49/100))) ≤ rhoBudget 1 (49/100) :=
  rhoBudget_ge_standard (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example {d n : ℕ} {a b e δ : ℝ} (hd : 1 ≤ d) (hn : 0 < n)
    (ha : 0 < a) (ha' : a < 1/2) (hb : 0 < b) (hb' : b < 1/2)
    (he : 0 < e) (he' : e ≤ 1) (hδ : 0 < δ) (hδ' : δ < 1/2)
    (P : Measure (LabeledEx d)) [IsProbabilityMeasure P]
    (w : Fin (d+1) → ℝ) (hw : 1 ≤ l2Norm w)
    (hc : ∀ j, |w j| ≤ ((1:ℝ)*Real.sqrt ((d+1:ℕ):ℝ))^(d+1))
    (hs : P { x | (∀ j, |x.1 j| ≤ 1) ∧ 1 ≤ dot w (liftLabeled x) } = 1)
    (hp : alg1SampleThreshold (d+1) a b e δ (gridRoundness d 1) ≤ (n:ℝ)) : True := by
  have h0 := theorem2_part2_pac_boolean_cube (C_VC := 0) hd hn ha ha' hb hb' he he' hδ hδ'
    P w hw hc hs hp (by simp)
  have h1 := theorem2_part2_pac_halfspaces (C_VC := 0) hd hn le_rfl ha ha' hb hb' he he' hδ hδ'
    P w hw hc hs hp (by simp)
  trace_state
  trivial

example {d n : ℕ} (M : (Fin n → Fin (d+1) → ℝ) → Measure (Alg1Output (d+1)))
    (e δ ρ : ℝ) (hz : ProbZCDP M HammingAdj ρ) (hp : ProbApproxDP M HammingAdj e δ) :
    ProbZCDP (fun Z : Fin n → LabeledEx d => M (liftSample Z)) HammingAdj ρ ∧
    ProbApproxDP (fun Z : Fin n → LabeledEx d => M (liftSample Z)) HammingAdj e δ := by
  have adj : ∀ X Y : Fin n → LabeledEx d, HammingAdj X Y → HammingAdj (liftSample X) (liftSample Y) := by
    intro X Y h
    unfold HammingAdj HammingDist hammingDist at *
    refine le_trans (Finset.card_le_card ?_) h
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    exact fun eq => hi (congrArg liftLabeled eq)
  exact ⟨⟨fun X => hz.1 _, hz.2.1, fun X Y h => hz.2.2 _ _ (adj X Y h)⟩,
    ⟨fun X => hp.1 _, hp.2.1, hp.2.2.1, fun X Y h => hp.2.2.2 _ _ (adj X Y h)⟩⟩
open DPTheory DPTheory.Paper06 MeasureTheory Set
open scoped ENNReal Classical
set_option maxHeartbeats 1500000
example :
    let S : Fin 2 → Fin 2 → ℝ := ![![1,0],![-1,0]]
    feasibleCone S = ∅ ∧
    ∀ B : Matrix (Fin 2) (Fin 2) ℝ,
      volume (toEuclid '' ({u | B.mulVec u ∈ feasibleCone S} ∩ unitBall 2)) = 0 := by
  intro S
  have empty : feasibleCone S = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro w h
    have a := h 0
    have b := h 1
    norm_num [S, dot, Fin.sum_univ_two] at a b
    linarith
  let M := Matrix.of fun a b => (∑ i : Fin 2, (1:ℝ) * S i a * S i b) /
    (((2:ℕ):ℝ) * ((∑ _i : Fin 2, (1:ℝ)) / ((2:ℕ):ℝ)))
  have herm : M.IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    simp [M, Fin.sum_univ_two]
    ring
  have unit : ∀ i, l2Norm (S i) = 1 := by
    intro i
    fin_cases i <;> norm_num [S, l2Norm, normSq, Fin.sum_univ_two]
  have zero : OpNormLe (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
    intro v
    simp [l2Norm, normSq]
  have growth := lemma4_part3_perturbed_cone_volume_growth (D := 2) (n := 2)
    (γ := 1/16) (ε_a := 0) (δ_eig := 0) (δ_rnd := 0)
    (by decide) (by decide) (by norm_num) (by norm_num) le_rfl (by norm_num)
    le_rfl (by norm_num) le_rfl (by norm_num) S
    (by intro i h; have := unit i; simp [h, l2Norm, normSq] at this)
    1 (by simp) S (fun i => (unit i).le)
    (by intro i; simp [precondDataset, normalizeVec, unit]; simp [l2Norm, normSq])
    (fun _ => 1) (fun _ => zero_le_one) (by norm_num)
    (by norm_num [S, l2Norm, normSq, Fin.sum_univ_two]) M herm (fun _ => le_rfl)
    (by change MatLe M (M + _); intro v
        rw [Matrix.add_mulVec, dot_add_right, smul_one_mulVec, dot_smul_right, dot_self]
        have := normSq_nonneg v
        exact le_add_of_nonneg_right (by positivity))
    0 0 zero zero 0
  have volumeBound := growth.2.2.1
  simp [empty] at volumeBound
  exact ⟨empty, by simp [empty]⟩
```

</details>

<details>
<summary>All 728 local declarations, sorted by name</summary>

Each row gives the declaration kind, exact transitive axiom set and name. The common flags are all false and there is no override.

```text
thm Classical.choice,Quot.sound,propext DPTheory.HammingAdj.congr_simp
def Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1Output
ind Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec
def Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec._sizeOf_1
def Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec._sizeOf_inst
def Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.casesOn
def Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.ctorIdx
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.hK
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.hR
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.hn
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.hρ_pos
ctor Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.mk
def Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.mk._flat_ctor
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.mk.congr_simp
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.mk.inj
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.mk.injEq
def Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.mk.noConfusion
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.mk.sizeOf_spec
def Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.noConfusion
def Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.noConfusionType
rec Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.rec
def Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.recOn
def Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.varG
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.varG._proof_1
thm propext DPTheory.Paper06.Alg1PrivacySpec.varG._proof_2
thm propext DPTheory.Paper06.Alg1PrivacySpec.varG._proof_3
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.varG_ne_zero
def Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.varL
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.varL._proof_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.varL_ne_zero
def Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.varM
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.varM._proof_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.varM_ne_zero
def Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.varZ
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.varZ_ne_zero
def Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.γ
def Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PrivacySpec.ρ_round
def Classical.choice,Quot.sound,propext DPTheory.Paper06.Alg1PubState
ind Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory
def Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.S_tilde
def Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory._sizeOf_1
def Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory._sizeOf_inst
def Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.casesOn
def Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.ctorIdx
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.hK
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.hn
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.hnorm
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.hx_def
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.hy0
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.hy_step
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.hz0
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.hz_step
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.hγ
ctor Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.mk
def Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.mk._flat_ctor
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.mk.inj
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.mk.injEq
def Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.mk.noConfusion
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.mk.sizeOf_spec
def Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.noConfusion
def Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.noConfusionType
rec Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.rec
def Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.recOn
def Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.x
def Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.y
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.y_mem_ball
def Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.z
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.z_mem_ball
def Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.γ
def Classical.choice,Quot.sound,propext DPTheory.Paper06.LCTrajectory.ξ
def Classical.choice,Quot.sound,propext DPTheory.Paper06.LabeledEx
def Classical.choice,Quot.sound,propext DPTheory.Paper06.MatLe
def Classical.choice,Quot.sound,propext DPTheory.Paper06.OpNormLe
def Classical.choice,Quot.sound,propext DPTheory.Paper06.RoundTranscript
def Classical.choice,Quot.sound,propext DPTheory.Paper06.SingValBounds
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.SingValBounds.abs_det_ge_and_isUnit
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.SingValBounds.entry_le_smax
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.SingValBounds.inv_opNormLe
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.SingValBounds.mul
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.SingValBounds.of_orthogonal_diag
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.SingValBounds.of_perturbation
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.SingValBounds.smul_pos
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.abs_dot_le_l2Norm_mul
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.access1_grad_sensitivity
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.access2_empH_sensitivity
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.access3_dualMass_sensitivity
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.access4_secondMoment_sensitivity
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1Access1Measure
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1Access1Measure._proof_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1Access1Measure_probZCDP
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1Access2Measure
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1Access2Measure._proof_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1Access2Measure_probZCDP
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1Access3Measure
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1Access3Measure._proof_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1Access3Measure_probZCDP
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveAccess1Kernel
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveAccess1Kernel._f
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveAccess1Kernel._proof_1
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveAccess1Kernel._sunfold
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveAccess1Kernel.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveAccess1Kernel.eq_2
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveAccess1Kernel.eq_def
def none DPTheory.Paper06.alg1AdaptiveAccess1Kernel.match_1
thm none DPTheory.Paper06.alg1AdaptiveAccess1Kernel.match_1.congr_eq_1
thm none DPTheory.Paper06.alg1AdaptiveAccess1Kernel.match_1.congr_eq_2
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveAccess1_probZCDP
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveAccess1_probZCDP._f
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveOutput
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveOutputKernel
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveOutput_eq_map
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveRoundAppendKernel
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveRoundAppendKernel._proof_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveRoundAppendKernel._proof_2
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveRoundAppendKernel._proof_3
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveRoundAppendKernel.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveRoundAppend_probZCDP
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveTranscript
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveTranscript.eq_1
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveTranscriptKernel
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveTranscriptKernel._f
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveTranscriptKernel._sunfold
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveTranscriptKernel.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveTranscriptKernel.eq_2
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveTranscriptKernel.eq_def
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveTranscript_probZCDP
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1AdaptiveTranscript_probZCDP._f
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1Basis
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1Basis.eq_1
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1BasisAt
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1BasisAt.congr_simp
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1BasisAt.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1Basis_isUnit
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1Basis_isUnit._f
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1DecodeOutput
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1DecodeOutput.eq_1
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1EventE1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1EventE1.eq_1
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1EventE2
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1EventE3
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1EventE4
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1EventE5
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1FailureSet
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1FailureSet.eq_1
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1FailureSet.match_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1FailureSet.match_1.congr_eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1FailureSet.match_1.congr_eq_2
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1InnerSteps
thm propext DPTheory.Paper06.alg1InnerSteps._proof_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1InnerSteps.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1InnerSteps_pos
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1PACJointLaw
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1PrescribedSpec
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1PrescribedSpec._proof_2
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1PrescribedSpec._proof_3
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1PrescribedSpec._proof_4
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1PrescribedSpec.congr_simp
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1PrescribedSpec.eq_1
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1QueryGrad
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1QueryH
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1QueryM
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1QueryZ
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1RoundGradNoise
thm none DPTheory.Paper06.alg1RoundGradNoise._proof_1
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1RoundMeasure
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1RoundMeasure._proof_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1RoundMeasure_probZCDP
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1RoundNoiseL
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1RoundNoiseMatE
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1RoundNoiseMatE.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1RoundNoiseMatE_isHermitian
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1RoundNoiseZ
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1RoundTrajectory
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1RoundTrajectory._proof_10
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1RoundTrajectory._proof_12
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1RoundTrajectory._proof_2
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1RoundTrajectory._proof_3
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1RoundTrajectory._proof_4
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1RoundTrajectory._proof_5
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1RoundTrajectory._proof_6
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1RoundTrajectory.congr_simp
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1SampleThreshold
thm propext DPTheory.Paper06.alg1SampleThreshold._proof_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1SampleThreshold_implies_S0
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1State
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1State._f
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1State._sunfold
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1State.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1State.eq_2
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1State.eq_def
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1State.match_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1State.match_1.congr_eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1State.match_1.congr_eq_2
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1StateAt
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1StateAt.congr_simp
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1StateAt.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1StateAt_succ
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1StateAt_succ._proof_2
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1StateStep
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1StateStep.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1_events_imply_lemma3_bounds
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1_events_imply_lemma3_bounds._proof_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alg1_events_imply_lemma3_bounds._proof_3
def Classical.choice,Quot.sound,propext DPTheory.Paper06.alphaLC
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alphaLC.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.alphaLC_pos
def Classical.choice,Quot.sound,propext DPTheory.Paper06.bigALC
def Classical.choice,Quot.sound,propext DPTheory.Paper06.bigALCPrev
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.bigALCPrev.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.bigALCPrev_succ
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.bigALCPrev_zero
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.bigALC_eq_div
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.bigALC_mul_one_sub_tau
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.bigALC_pos
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.bigALC_sub_prev
def Classical.choice,Quot.sound,propext DPTheory.Paper06.clip
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.clip_eq_left
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.clip_eq_right
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.clip_eq_self
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.clip_ge_left
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.clip_le_right
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.cone_volume_transport_linear
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.continuous_symRescalingFlat
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.det_le_det_of_loewner
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.deterministic_nonconstant_not_probZCDP
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dist_toEuclid
def Classical.choice,Quot.sound,propext DPTheory.Paper06.dot
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dot.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dot_add_left
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dot_add_right
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dot_comm
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dot_le_l2Norm_mul
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dot_mulVec_eq_star_dotProduct
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dot_mulVec_transpose
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dot_neg_left
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dot_neg_right
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dot_self
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dot_smul_left
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dot_smul_right
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dot_sq_le_normSq_mul
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dot_sub_left
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dot_sub_right
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dot_sum_left
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dot_sum_right
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dot_zero_left
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.dot_zero_right
def Classical.choice,Quot.sound,propext DPTheory.Paper06.empDualMass
def Classical.choice,Quot.sound,propext DPTheory.Paper06.empDualVec
def Classical.choice,Quot.sound,propext DPTheory.Paper06.empErr
def Classical.choice,Quot.sound,propext DPTheory.Paper06.empH
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.empH_zero
def Classical.choice,Quot.sound,propext DPTheory.Paper06.empPsi
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.empPsi_convex_and_smooth
def Classical.choice,Quot.sound,propext DPTheory.Paper06.empSecondMomentMat
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.empSecondMomentMat.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.empSecondMomentMat_isHermitian
def Classical.choice,Quot.sound,propext DPTheory.Paper06.feasibleCone
def Classical.choice,Quot.sound,propext DPTheory.Paper06.flattenMat
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.flattenMat.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.flattenMat_unflattenMat
def Classical.choice,Quot.sound,propext DPTheory.Paper06.frobNorm
def Classical.choice,Quot.sound,propext DPTheory.Paper06.frobNormSq
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.frobNormSq.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.frobNormSq_orthogonal_left
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.frobNormSq_orthogonal_right
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.frobNormSq_outer
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.frobNormSq_specMap_sub_le
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.frobNormSq_symmetrizeMat_le
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.frobNormSq_transpose
def Classical.choice,Quot.sound,propext DPTheory.Paper06.gaussianRealKernel
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.gaussianRealKernel.congr_simp
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.gaussianReal_eq_withDensity_ratio
def Classical.choice,Quot.sound,propext DPTheory.Paper06.gaussianVecKernel
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.gaussianVecKernel.congr_simp
def Classical.choice,Quot.sound,propext DPTheory.Paper06.gaussianVecMeasure
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.gaussianVecMeasure.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.gaussianVecMeasure_eq_withDensity_ratio
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.gaussianVecMeasure_eq_withDensity_volume
def Classical.choice,Quot.sound,propext DPTheory.Paper06.gaussianVecPDF
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.gaussianVecPDF.eq_1
def Classical.choice,Quot.sound,propext DPTheory.Paper06.gaussianVecRatio
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.gaussianVecRatio.eq_1
def Classical.choice,Quot.sound,propext DPTheory.Paper06.gradEmpPsi
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.gradEmpPsi.eq_1
def Classical.choice,Quot.sound,propext DPTheory.Paper06.gridRoundness
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.gridRoundness.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.gridRoundness_lt_one
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.gridRoundness_pos
def Classical.choice,Quot.sound,propext DPTheory.Paper06.hGamma
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.hGamma.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.hGamma_eq_min
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.hGamma_le_one
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.hGamma_nonneg
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.hGamma_of_ge
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.hGamma_of_mem
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.hGamma_of_nonpos
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.halting_sandwich
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.halting_sandwich_pointwise
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.hammingAdj_exists_diff
def Classical.choice,Quot.sound,propext DPTheory.Paper06.iidSampleLaw
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.instIsMarkovKernelAlg1Access1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.instIsMarkovKernelAlg1Output
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.instIsMarkovKernelAlg1RoundAppend
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.instIsMarkovKernelAlg1Transcript
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.instIsMarkovKernelGaussianReal
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.instIsMarkovKernelGaussianVec
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.instIsProbabilityMeasureAlg1PACJoint
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.instIsProbabilityMeasureGaussianVecMeasure
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.instIsProbabilityMeasureIidSample
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.inv_two_alpha_tau_gt
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.isMarkovKernel_map_of_measurable
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.kernel_compProd_eval
def Classical.choice,Quot.sound,propext DPTheory.Paper06.l2Norm
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.l2Norm.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.l2Norm_add_le
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.l2Norm_eq_zero_iff
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.l2Norm_liftLabeled_le
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.l2Norm_neg
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.l2Norm_nonneg
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.l2Norm_normalizeVec_eq_one
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.l2Norm_normalizeVec_le_one
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.l2Norm_smul
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.l2Norm_sq
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.l2Norm_sub_le
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.l2Norm_sum_le
def Classical.choice,Quot.sound,propext DPTheory.Paper06.lcAllQueryPoints
thm none DPTheory.Paper06.lcAllQueryPoints._proof_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lcAllQueryPoints.eq_1
def Classical.choice,Quot.sound,propext DPTheory.Paper06.lcQueryPoint
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lcQueryPoint.eq_1
def Classical.choice,Quot.sound,propext DPTheory.Paper06.lcState
def Classical.choice,Quot.sound,propext DPTheory.Paper06.lcState._f
thm propext DPTheory.Paper06.lcState._proof_1
def Classical.choice,Quot.sound,propext DPTheory.Paper06.lcState._sunfold
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lcState.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lcState.eq_2
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lcState.eq_def
def Classical.choice,Quot.sound,propext DPTheory.Paper06.lcState.match_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lcState.match_1.congr_eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lcState.match_1.congr_eq_2
def Classical.choice,Quot.sound,propext DPTheory.Paper06.lcWeight
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lemma1_hadamard_norm_to_roundness
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lemma1_roundness_ball_inscribed
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lemma1_roundness_bool_log
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lemma1_roundness_volume_ratio
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lemma2_accelerated_primal_dual
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lemma3_cone_volume_growth
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lemma4_fp_volume_growth_factor
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lemma4_part1_matrix_conditioning
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lemma4_part1_unconditional_conditioning
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lemma4_part2_halting_returned_output
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lemma4_part3_perturbed_cone_volume_growth
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich
def Classical.choice,Quot.sound,propext DPTheory.Paper06.liftLabeled
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.liftLabeled.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.liftLabeled_ne_zero
def Classical.choice,Quot.sound,propext DPTheory.Paper06.liftSample
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lintegral_gaussianPDF_ratio_rpow
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.lintegral_gaussianVecRatio_rpow
def Classical.choice,Quot.sound,propext DPTheory.Paper06.localDualWeight
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.localDualWeight_le_one
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.localDualWeight_nonneg
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurableEmbedding_sum_inl
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurableEmbedding_sum_inr
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurableSet_alg1FailureSet
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurableSet_jointFailure
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurableSet_misclassSet
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_alg1DecodeOutput
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_alg1QueryGrad
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_alg1QueryH
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_alg1QueryM
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_alg1QueryZ
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_alg1State
def Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_alg1State._f
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_alg1StateStep
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_const_smul_vec
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_dot_left
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_dot_pair
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_empDualMass
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_empDualMass_pair
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_empErr_vec
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_empH
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_empH_pair
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_empSecondMomentFlat
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_empSecondMomentFlat_pair
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_gaussianPDF_comp
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_gaussianPDF_uncurry
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_gaussianReal_comp
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_gaussianVecMeasure_comp
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_gradEmpPsi
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_gradEmpPsi_pair
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_hGamma
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_l2Norm
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_lcAllQueryPoints
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_lcQueryPoint
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_lcState
def Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_lcState._f
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_liftLabeled
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_liftSample
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_localDualWeight
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_localDualWeight_pair
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_matMul_flat
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_mulVec_flat
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_normalizeVec
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_precondDataset_alg1Basis
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_precondDataset_pair
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_projBall
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_qGamma
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_signBool
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.measurable_symRescalingFlat
def Classical.choice,Quot.sound,propext DPTheory.Paper06.misclassSet
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.never_halting_fails_prob_utility
def Classical.choice,Quot.sound,propext DPTheory.Paper06.normSq
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.normSq.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.normSq_add
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.normSq_eq_zero_iff
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.normSq_flattenMat
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.normSq_neg
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.normSq_nonneg
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.normSq_smul
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.normSq_star_eigenvectorUnitary_mulVec
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.normSq_sub
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.norm_toEuclid
def Classical.choice,Quot.sound,propext DPTheory.Paper06.normalizeVec
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.normalizeVec.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.one_add_sum_le_prod_one_add
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.one_le_prod_real
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.opNormLe_abs_det_le
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.opNormLe_abs_quad
def Classical.choice,Quot.sound,propext DPTheory.Paper06.outputPopErr
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.outputPopErr.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.outputPopErr.eq_2
def Classical.choice,Quot.sound,propext DPTheory.Paper06.outputPopErr.match_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.outputPopErr.match_1.congr_eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.outputPopErr.match_1.congr_eq_2
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.pac_union_bound_transfer
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.pd_pointwise_ge
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.pd_pointwise_identity
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.perturbation_id_singVal_and_det
def Classical.choice,Quot.sound,propext DPTheory.Paper06.popErr
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.popErr_le_one
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.popErr_nonneg
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.popErr_zero
def Classical.choice,Quot.sound,propext DPTheory.Paper06.precondDataset
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.precondDataset.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.precondDataset_norm_le_one
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.probApproxDP_postprocess_map
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.probZCDP_adaptive_compProd_gaussianReal
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.probZCDP_adaptive_compProd_gaussianVec
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.probZCDP_adaptive_pi_gaussianVec
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.probZCDP_adaptive_pi_of_density
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.probZCDP_map_equiv
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.probZCDP_postprocess_map
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.probZCDP_toProbApproxDP
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.probZCDP_toProbApproxDP_calibrated
def Classical.choice,Quot.sound,propext DPTheory.Paper06.projBall
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.projBall_mem
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.projBall_optimality
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.projBall_prox_max
def Classical.choice,Quot.sound,propext DPTheory.Paper06.psiGamma
thm propext DPTheory.Paper06.psiGamma._proof_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.psiGamma_convex_and_smooth
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.psiGamma_lipschitz
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.psiGamma_nonneg
def Classical.choice,Quot.sound,propext DPTheory.Paper06.qGamma
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.qGamma_le_one
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.qGamma_lipschitz
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.qGamma_nonneg
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.qGamma_of_ge
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.qGamma_of_mem
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.qGamma_of_nonpos
def Classical.choice,Quot.sound,propext DPTheory.Paper06.rAGD
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.remark1_momentum_noise_cancellation
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.remark2_quarter_net_constant
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.remark2_quarter_net_eigen_bound
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.renyiDiv_compProd_of_density
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.renyiDiv_extract_moment
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.renyiDiv_le_of_moment
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.renyiDiv_map_equiv
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.renyiDiv_map_le
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.renyiDiv_pi_le_sum
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.renyiDiv_prod_le_add
def Classical.choice,Quot.sound,propext DPTheory.Paper06.rescalingFn
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.rescalingFn_lipschitz
def Classical.choice,Quot.sound,propext DPTheory.Paper06.rhoBudget
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.rhoBudget_ge_standard
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.rhoBudget_props
def Classical.choice,Quot.sound,propext DPTheory.Paper06.roundCount
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.roundCount_props
def Classical.choice,Quot.sound,propext DPTheory.Paper06.signBool
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.signBool.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.smul_mat_mulVec
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.smul_one_mulVec
def Classical.choice,Quot.sound,propext DPTheory.Paper06.specMap
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.specMap.congr_simp
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.specMap.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.specMap_congr_of_lipschitz
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.specMap_det
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.specMap_eigenvalue_ge_of_loewner
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.specMap_id
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.specMap_isHermitian
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.specMap_mul
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.specMap_one
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.specMap_quadForm
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.sq_le_two_pow_two_mul_sub_one
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.sum_alphaLC
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.sum_fin_succ_eq
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.sum_sq_fin_succ
def Classical.choice,Quot.sound,propext DPTheory.Paper06.symRescalingFlat
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.symRescalingFlat.eq_1
def Classical.choice,Quot.sound,propext DPTheory.Paper06.symRescalingMat
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.symRescalingMat_diagonal
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.symRescalingMat_eq_specMap
def Classical.choice,Quot.sound,propext DPTheory.Paper06.symmetrizeMat
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.symmetrizeMat.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.symmetrizeMat_eq_self_of_isHermitian
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.symmetrizeMat_isHermitian
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.symmetrizeMat_roundW0_eq
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.table2_constant_1300_continuous
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.table2_constant_1300_discrete
def Classical.choice,Quot.sound,propext DPTheory.Paper06.tauLC
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.tauLC_le_one
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.tauLC_pos
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.theorem1_alg1_adaptive_privacy
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.theorem1_alg1_schedule_probZCDP_and_probApproxDP
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.theorem1_privacy_adaptive_probApproxDP
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.theorem1_privacy_adaptive_probZCDP
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.theorem2_arithmetic_complexity
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.theorem2_part1_absolute_violations
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.theorem2_part1_homogeneous_lp
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.theorem2_part1_homogeneous_lp._proof_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.theorem2_part2_pac_boolean_cube
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.theorem2_part2_pac_halfspaces
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.theorem2_part2_pac_halfspaces._proof_2
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.theorem2_volume_contradiction_termination
def Classical.choice,Quot.sound,propext DPTheory.Paper06.toEuclid
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.toEuclid._proof_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.toEuclid.eq_1
def Classical.choice,Quot.sound,propext DPTheory.Paper06.trPrefix
thm none DPTheory.Paper06.trPrefix._proof_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.trPrefix.congr_simp
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.unconditional_rescaling_conditioning
def Classical.choice,Quot.sound,propext DPTheory.Paper06.unflattenMat
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.unflattenMat.eq_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.unflattenMat_flattenMat
def Classical.choice,Quot.sound,propext DPTheory.Paper06.unitBall
def Classical.choice,Quot.sound,propext DPTheory.Paper06.unitSphere
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.volume_growth_constant_bounds
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.witness_adaptive_basis_feedback_2round
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.witness_lemma1_bool_d2
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.witness_lemma2_primal_dual_concrete
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.witness_theorem1_alg1_concrete
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.witness_theorem1_alg1_concrete._proof_1
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.witness_theorem1_alg1_concrete._proof_2
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.witness_theorem1_alg1_concrete._proof_3
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.witness_theorem1_alg1_concrete._proof_4
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.witness_theorem1_alg1_concrete._proof_5
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.witness_theorem1_alg1_concrete._proof_6
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.witness_unconditional_rescaling_adversarial
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.zero_measure_not_probApproxDP
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.zero_measure_not_probMeasure
thm Classical.choice,Quot.sound,propext DPTheory.Paper06.zero_measure_not_probZCDP
thm Classical.choice,Quot.sound,propext MeasurableEquiv.piFinSuccAbove.eq_1
thm Classical.choice,Quot.sound,propext MeasurableEquiv.prodComm.eq_1
thm none _private.R2.0.DPTheory.Paper06.alg1AdaptiveAccess1Kernel.match_1.eq_1
thm none _private.R2.0.DPTheory.Paper06.alg1AdaptiveAccess1Kernel.match_1.eq_2
def none _private.R2.0.DPTheory.Paper06.alg1AdaptiveAccess1Kernel.match_1.splitter
def none _private.R2.0.DPTheory.Paper06.alg1AdaptiveAccess1_probZCDP.match_1_1
def none _private.R2.0.DPTheory.Paper06.alg1AdaptiveTranscript_probZCDP.match_1_1
def Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.alg1Basis_isUnit.match_1_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.alg1FailureSet.match_1.eq_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.alg1FailureSet.match_1.eq_2
def Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.alg1FailureSet.match_1.splitter
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.alg1InnerSteps_pos._proof_1_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.alg1PrescribedSpec._proof_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.alg1RoundTrajectory._abel_7
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.alg1RoundTrajectory._proof_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.alg1SampleThreshold_implies_S0._proof_1_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.alg1SampleThreshold_implies_S0._proof_1_2
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.alg1State.match_1.eq_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.alg1State.match_1.eq_2
def Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.alg1State.match_1.splitter
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.alg1StateAt_succ._proof_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.alg1_events_imply_lemma3_bounds._proof_1_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.alg1_events_imply_lemma3_bounds._proof_2
thm propext _private.R2.0.DPTheory.Paper06.alg1_events_imply_lemma3_bounds._simp_1_2
thm propext _private.R2.0.DPTheory.Paper06.alg1_events_imply_lemma3_bounds._simp_1_3
thm propext _private.R2.0.DPTheory.Paper06.alg1_events_imply_lemma3_bounds._simp_1_4
thm propext _private.R2.0.DPTheory.Paper06.alg1_events_imply_lemma3_bounds._simp_1_5
thm propext _private.R2.0.DPTheory.Paper06.alg1_events_imply_lemma3_bounds._simp_1_6
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.alg1_events_imply_lemma3_bounds._simp_1_7
thm propext _private.R2.0.DPTheory.Paper06.alg1_events_imply_lemma3_bounds._simp_1_8
thm propext _private.R2.0.DPTheory.Paper06.bigALC_eq_div._simp_1_1
thm propext _private.R2.0.DPTheory.Paper06.bigALC_eq_div._simp_1_2
thm propext _private.R2.0.DPTheory.Paper06.bigALC_eq_div._simp_1_3
thm propext _private.R2.0.DPTheory.Paper06.bigALC_eq_div._simp_1_4
thm propext _private.R2.0.DPTheory.Paper06.bigALC_eq_div._simp_1_5
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.bigALC_eq_div._simp_1_6
thm propext _private.R2.0.DPTheory.Paper06.bigALC_eq_div._simp_1_7
thm propext _private.R2.0.DPTheory.Paper06.bigALC_mul_one_sub_tau._simp_1_1
thm propext _private.R2.0.DPTheory.Paper06.bigALC_mul_one_sub_tau._simp_1_2
thm propext _private.R2.0.DPTheory.Paper06.bigALC_mul_one_sub_tau._simp_1_3
thm propext _private.R2.0.DPTheory.Paper06.bigALC_mul_one_sub_tau._simp_1_4
thm propext _private.R2.0.DPTheory.Paper06.bigALC_mul_one_sub_tau._simp_1_5
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.bigALC_mul_one_sub_tau._simp_1_6
thm propext _private.R2.0.DPTheory.Paper06.bigALC_mul_one_sub_tau._simp_1_7
def Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.deterministic_nonconstant_not_probZCDP.match_1_1
thm Quot.sound,propext _private.R2.0.DPTheory.Paper06.frobNormSq_outer._simp_1_1
thm Quot.sound,propext _private.R2.0.DPTheory.Paper06.frobNormSq_outer._simp_1_2
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.gram_matrix_props
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.gridRoundness_lt_one._proof_1_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.hammingAdj_exists_diff._proof_1_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.instIsMarkovKernelGaussianReal._proof_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.instIsProbabilityMeasureGaussianVecMeasure._proof_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.instIsProbabilityMeasureIidSample._proof_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lcState.match_1.eq_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lcState.match_1.eq_2
def Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lcState.match_1.splitter
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma1_hadamard_norm_to_roundness._proof_1_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma1_roundness_ball_inscribed._proof_1_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma1_roundness_bool_log._proof_1_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._proof_1_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._proof_1_2
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._proof_1_3
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._proof_1_4
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._simp_1_10
thm propext _private.R2.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._simp_1_11
thm propext _private.R2.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._simp_1_5
thm propext _private.R2.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._simp_1_6
thm propext _private.R2.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._simp_1_7
thm propext _private.R2.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._simp_1_8
thm propext _private.R2.0.DPTheory.Paper06.lemma2_accelerated_primal_dual._simp_1_9
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma3_cone_volume_growth._proof_1_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma3_cone_volume_growth._proof_1_19
thm propext _private.R2.0.DPTheory.Paper06.lemma3_cone_volume_growth._simp_1_10
thm propext _private.R2.0.DPTheory.Paper06.lemma3_cone_volume_growth._simp_1_4
thm propext _private.R2.0.DPTheory.Paper06.lemma3_cone_volume_growth._simp_1_5
thm propext _private.R2.0.DPTheory.Paper06.lemma3_cone_volume_growth._simp_1_6
thm propext _private.R2.0.DPTheory.Paper06.lemma3_cone_volume_growth._simp_1_7
thm propext _private.R2.0.DPTheory.Paper06.lemma3_cone_volume_growth._simp_1_8
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma3_cone_volume_growth._simp_1_9
def Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma3_cone_volume_growth.match_1_12
def Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma3_cone_volume_growth.match_1_14
def Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma3_cone_volume_growth.match_1_20
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma4_fp_volume_growth_factor._proof_1_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma4_part1_matrix_conditioning._abel_1_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma4_part1_matrix_conditioning._proof_1_12
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma4_part1_matrix_conditioning._proof_1_2
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma4_part1_matrix_conditioning._proof_1_3
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma4_part1_matrix_conditioning._proof_1_4
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma4_part1_matrix_conditioning._simp_1_10
thm propext _private.R2.0.DPTheory.Paper06.lemma4_part1_matrix_conditioning._simp_1_11
thm propext _private.R2.0.DPTheory.Paper06.lemma4_part1_matrix_conditioning._simp_1_5
thm propext _private.R2.0.DPTheory.Paper06.lemma4_part1_matrix_conditioning._simp_1_6
thm propext _private.R2.0.DPTheory.Paper06.lemma4_part1_matrix_conditioning._simp_1_7
thm propext _private.R2.0.DPTheory.Paper06.lemma4_part1_matrix_conditioning._simp_1_8
thm propext _private.R2.0.DPTheory.Paper06.lemma4_part1_matrix_conditioning._simp_1_9
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma4_part1_unconditional_conditioning._proof_1_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma4_part1_unconditional_conditioning._proof_1_2
thm propext _private.R2.0.DPTheory.Paper06.lemma4_part3_perturbed_cone_volume_growth._simp_1_1
thm propext _private.R2.0.DPTheory.Paper06.lemma4_part3_perturbed_cone_volume_growth._simp_1_2
thm propext _private.R2.0.DPTheory.Paper06.lemma4_part3_perturbed_cone_volume_growth._simp_1_3
thm propext _private.R2.0.DPTheory.Paper06.lemma4_part3_perturbed_cone_volume_growth._simp_1_4
thm propext _private.R2.0.DPTheory.Paper06.lemma4_part3_perturbed_cone_volume_growth._simp_1_5
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma4_part3_perturbed_cone_volume_growth._simp_1_6
thm propext _private.R2.0.DPTheory.Paper06.lemma4_part3_perturbed_cone_volume_growth._simp_1_7
def Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma4_part3_perturbed_cone_volume_growth.match_1_8
thm propext _private.R2.0.DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich._simp_1_1
thm propext _private.R2.0.DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich._simp_1_2
thm propext _private.R2.0.DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich._simp_1_3
thm propext _private.R2.0.DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich._simp_1_4
thm propext _private.R2.0.DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich._simp_1_5
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich._simp_1_6
thm propext _private.R2.0.DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich._simp_1_7
def none _private.R2.0.DPTheory.Paper06.measurable_alg1State.match_1_1
def Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.measurable_gaussianReal_comp.match_1_1
def Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.measurable_gaussianVecMeasure_comp.match_1_1
def none _private.R2.0.DPTheory.Paper06.measurable_lcState.match_1_1
thm Quot.sound _private.R2.0.DPTheory.Paper06.measurable_of_comp
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.outputPopErr.match_1.eq_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.outputPopErr.match_1.eq_2
def Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.outputPopErr.match_1.splitter
def Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.probZCDP_adaptive_pi_gaussianVec.match_1_1
def none _private.R2.0.DPTheory.Paper06.probZCDP_adaptive_pi_of_density.match_1_1
thm propext _private.R2.0.DPTheory.Paper06.projBall_prox_max._simp_1_1
thm propext _private.R2.0.DPTheory.Paper06.projBall_prox_max._simp_1_2
thm propext _private.R2.0.DPTheory.Paper06.projBall_prox_max._simp_1_3
thm propext _private.R2.0.DPTheory.Paper06.projBall_prox_max._simp_1_4
thm propext _private.R2.0.DPTheory.Paper06.projBall_prox_max._simp_1_5
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.projBall_prox_max._simp_1_6
thm propext _private.R2.0.DPTheory.Paper06.projBall_prox_max._simp_1_7
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.sq_le_two_pow_two_mul_sub_one._proof_1_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.sq_le_two_pow_two_mul_sub_one._proof_1_2
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.sq_le_two_pow_two_mul_sub_one._proof_1_3
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.table2_constant_1300_continuous._proof_1_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.table2_constant_1300_discrete._proof_1_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_arithmetic_complexity._proof_1_1
def Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_part1_absolute_violations.match_1_3
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_part1_homogeneous_lp._proof_1_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_part1_homogeneous_lp._proof_1_17
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_part1_homogeneous_lp._proof_1_18
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_part1_homogeneous_lp._proof_1_19
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_part1_homogeneous_lp._proof_1_2
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_part1_homogeneous_lp._proof_1_32
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_part1_homogeneous_lp._proof_1_9
thm propext _private.R2.0.DPTheory.Paper06.theorem2_part1_homogeneous_lp._simp_1_3
thm propext _private.R2.0.DPTheory.Paper06.theorem2_part1_homogeneous_lp._simp_1_34
thm propext _private.R2.0.DPTheory.Paper06.theorem2_part1_homogeneous_lp._simp_1_4
thm propext _private.R2.0.DPTheory.Paper06.theorem2_part1_homogeneous_lp._simp_1_5
thm propext _private.R2.0.DPTheory.Paper06.theorem2_part1_homogeneous_lp._simp_1_6
def Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_part1_homogeneous_lp.match_1_12
def Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_part1_homogeneous_lp.match_1_14
def Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_part1_homogeneous_lp.match_1_27
def Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_part1_homogeneous_lp.match_1_30
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_part2_pac_halfspaces._proof_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_part2_pac_halfspaces._proof_1_1
thm propext _private.R2.0.DPTheory.Paper06.theorem2_part2_pac_halfspaces._simp_1_2
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_part2_pac_halfspaces._simp_1_3
thm propext _private.R2.0.DPTheory.Paper06.theorem2_part2_pac_halfspaces._simp_1_5
thm propext _private.R2.0.DPTheory.Paper06.theorem2_part2_pac_halfspaces._simp_1_6
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_volume_contradiction_termination._proof_1_3
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_volume_contradiction_termination._proof_1_4
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_volume_contradiction_termination._proof_1_5
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_volume_contradiction_termination._proof_1_6
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_volume_contradiction_termination._proof_1_7
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_volume_contradiction_termination._simp_1_8
def Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.theorem2_volume_contradiction_termination.match_1_1
thm Classical.choice,Quot.sound,propext _private.R2.0.DPTheory.Paper06.witness_lemma1_bool_d2._proof_1_1
```

</details>
