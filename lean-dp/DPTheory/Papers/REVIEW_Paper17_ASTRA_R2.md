# Paper 17 · Round 2 Lean 4 sign-off audit

**MAJOR REVISION.** The build and trust checks pass. The new randomized splits and Gaussian minimax proof are substantial repairs. I cannot certify all twelve findings closed. The main gaps are the reduction from an interleaved protocol to the assumed experiment, the Taylor and multivariate distribution arguments, the passage from weak convergence to moments, general-family IBP, and the clipping conditions for consistency. I found no kernel-level failure or refutation of a guarded Lean theorem.

L refers to [the audited module](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper17_SyntheticInference.lean), T to [the source paper](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/paper3_synthetic_inference.tex). IDs follow the [Round 1 report](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/REVIEW_Paper17_ASTRA.md). Lines are one-based. I treated the disclosed CLT/Slutsky, external optimization and hidden allocation results as exclusions. A theorem about the exact limiting Gaussian experiment still requires its own proof.

## Build, integrity and regression checks

| Check | Result |
|---|---|
| SHA-256 before | `b1762cec02eace0458fb0ee81146519644e05ab8464febed433da0b98a5298a6` |
| SHA-256 after | `b1762cec02eace0458fb0ee81146519644e05ab8464febed433da0b98a5298a6` |
| Lean 4.37.0, requested compile | Exit 0, 0 errors, 0 warnings, 72 axiom prints and successful gate |
| Independent full environment sweep | Exit 0, 818 distinct local names, 470 without private prefix and 348 private |
| Disallowed transitive axioms, local axioms, opaque, unsafe, partial, implemented_by, extern | 0 in each category, no exceptions |
| Regression comparison | All 446 Round 1 inventory names retain their recorded axiom sets. 372 additional names. All 11 original probes pass. |

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper17_SyntheticInference.lean
```

The last theorem starts at L16653. The namespace closes at L16701. Only prints and the final gate follow. The command at L16779–16843 ends with its log, then whitespace through EOF. No declaration follows the gate. I wrote the independent checker after that point in a temporary copy and verified its original prefix byte-for-byte with cmp. The checker uses the whole environment and excludes imported module indices, without filtering on namespace or accepting compiler exceptions. In particular it caught `finProdFinEquiv.eq_1` outside DPTheory.Paper17. It collects each declaration’s transitive axioms and checks its metadata. No sorryAx, holes, native_decide or additional trust mechanism surfaced. I did not run leanchecker or change any existing Lean file, configuration, source or prior report. Name and axiom retention alone cannot establish semantic equivalence to the earlier revision.

| Axiom set | Count |
|---|---:|
| Empty | 15 |
| propext | 204 |
| Quot.sound | 2 |
| propext, Quot.sound | 7 |
| propext, Classical.choice | 1 |
| propext, Classical.choice, Quot.sound | 589 |

## Material findings

### P1-1 · Partial, mixed transcript remains open

**L7813–8223, 8446–8890, 8971–9643 vs T372–396, 499–516.** The vector firewall is real. It clips record residuals, applies participation and public normalization, and flattens the strategy into predictable scalar coordinates using only completed rounds. The column and separation hypotheses are per record. The replacement proof bounds both records after applying C, so differing supports are allowed. The squared difference estimate gives the correct factor two. Probes L and S test the separation pitfall and a two-coordinate instance. The result uses a banded column bound, not a general restricted operator-norm hypothesis.

The canonical pair, binary tensor and adaptive joint bind are proved under curve regularity. At L9617 the caller already supplies a private M_sel and a private M_meas for every fixed selection output. The entire proof applies binary composition and postprocessing. No conditional Select/Gate kernels indexed by prior measurement history occur as inputs. No proof produces the pairwise measurable Blackwell simulators or establishes equality in law to the original alternating transcript. In particular a measurement-dependent selection need not have the selection-only marginal guarantee. A selection that just copies an earlier private measurement has zero conditional cost at fixed history, yet its marginal can distinguish datasets. The paper’s latent simulation step matters here.

L9544 proves both one-round inequalities with a deterministic rate envelope, including the generalized inverse. L9532 defines a mixture. The symmetric convex minorant mentioned in the comments is never constructed or proved valid. There is no subsampled vector protocol or iterated guarantee with those curves. The recursive tensorList has no consuming theorem. Supply the simulation and repeated envelope composition, or limit the mapping to the conditional two-stage reduction and one-round bounds.

### P1-2 · Randomized privacy result closed, old documentation still wrong

**L9678–10291 vs T403–414, 548–555.** The fixed joint proof retains (W,Y). The uniform permutation mixture uses public block sizes. The Bernoulli recursion uses a fresh coin for each occurrence, proves permutation invariance, descends through the multiset quotient and couples a common remainder with one extra coin. The joint release is averaged over that split. The postprocessing output is a product of B table laws with Fin n_pub rows. Privacy does not require the table kernel to be Gaussian. This does not itself establish inference-shard independence under a sampling model.

**Probe C is resolved on the new path.** For two identical values the second shard has size one with probability 2p(1−p), strictly positive for 0<p<1. The deterministic probe still succeeds, as it should. Remove the coupled i.i.d. claim at L2873–2878 for the old predicate. The header distinguishes the two paths correctly.

### P1-3 · Partial, Taylor and Hotelling steps remain open

**L10303–10804 vs T704–708, 817–855, 957–974.** The matrix algebra now uses an inverse and controls two error terms. But hRoot is the already expanded equation and hRem2 is exactly the quadratic bound. No score function of the parameter, derivative or root-to-Taylor argument is present. Probe N instantiates it for arbitrary displacement with identity matrices and s equal to minus that displacement. The proof has the correct leading minus on the remainder, missing in the L10307 comment.

L10360 derives orthogonality and sandwich splitting with an invertible Gram matrix. L10498 computes actual independent-sign moments. L10577 connects studentPivot to the scaled noncentral law given the projected limit representation. Those are real repairs.

L10671 assumes sample invertibility. L10775 defines a Gaussian pushforward. L10785 proves only the one-dimensional square identity, despite the preceding multivariate description. There is no a.s. invertibility proof under B>p, no law equality to an independently characterized central F distribution for p>1, and no use of hotellingFLaw in a theorem. Probe M shows why B>p alone does not control the totalized inverse. This is separate from the excluded noncentral comparisons. Prove these two missing steps or disclose the precise algebraic scope.

### P1-4 · Partial, consistency starts at moment convergence

**L10814–11323, 11324–11734 vs T1072–1125.** The actual integrated least-squares infimum, Schur identity, residual bounds and positive-trace normalization are present. Probe F2 rules out the impossible scalar moments from F. The probability mapping argument handles the good invertibility and trace event. But L11173 assumes all three blocks converge entrywise in probability. T1104–1107 derives exactly that intermediate statement by continuity, weak convergence, plug-in convergence and uniform integrability. Θ has no topology in the theorem. There is no corresponding Vitali step. The custom convergence predicate even permits zero base measure (Q), so use a probability-space corollary with the source assumptions.

The singular sequence has real Gaussian laws, an L¹ coupling and a diagnostic jump from zero to one. The collapsed example establishes the missing variance for c₀=0 only. The OLS example shows the 3 versus 1 mismatch and positive denominators, using the score itself as the feature vector. Extend the former to nonzero bias and connect the latter to the augmented measured basis for literal coverage of Part (2).

### P1-5 · Closed for Gaussian application, general lemma still conditional

**L5378–5450, 11743–12111, 12299–14228 vs T1155–1238.** The cosine prior score is identified a.e. away from the zero-density boundary, its square integrated and its IBP proved. The two ghost lemmas split out the replaced coordinate and derive the integrated identities from centering, Fisher domination and integrability. The Gaussian proof differentiates the sample density, supplies weighted IBP, and actually invokes the ghost lemmas at L14082 and L14140.

The generic contraction still takes free s and ρ_pi, hZ_ibp, hghost_zero and hghost_sq. No theorem derives the weighted identity from a general differentiable likelihood and smooth product prior. The Gaussian application discharges these premises. Calling the arbitrary-family statement full contraction at L51 obscures the remaining regularity reduction. Add a general wrapper or explicitly label the conditional theorem.

### P1-6 · Closed for the guarded risk

**L12113–12126, 12841–14458, 16653–16699 vs T1261–1276, 1332–1399.** The risk uses nested nonnegative extended integrals over samples and mechanism outputs and a supremum over the localized ball. Infinite risk is allowed. The estimator clamps the measurable output mean to the cosine box of half-width R/√d. Clamping decreases error there, and the linear IPM comparison bounds the squared error by W₁². Both Van Trees bounds are derived, positive coordinate risks established and the integrated sum compared with the supremum. The squared constant is correct. E still exercises the arithmetic helper. E2 establishes strict positivity for the actual private witness.

The interface requires positive n,d,R,μ, probability outputs, integrable coordinates and measurable means. It does not require measurability of the entire synthetic-law map or W₁ loss. The extended lower integral comparison is valid even then. For an ordinary expectation interpretation specify measurable loss, and retain the finite-moment scope.

### P1-7 · Finite-sample repair, false convergence gloss

**L14473–14627, 14700–15333, 16378–16564 vs T1291–1311, 1435–1498.** The coupling bound now integrates a supplied pathwise Grönwall estimate between mapped endpoints. The conditional expectation proof derives orthogonality on a probability space. The private estimator bound includes sampling, noise and clipping, and the cloud adds √(d/M). L15328 averages over all three sources of randomness and proves <0.3 at n=M=10000, d=100, C=40, μ_DP=1, ‖μ‖≤10. The probability estimate uses the correct threshold √log(1+η).

**L16383–16384 omits a necessary bias condition.** Take d=1, μ=R=1, C=2, t=1, μ_DP=1 and n increasing. Both ratios in the comment vanish. For X=1+Z with standard Gaussian Z the clipping bias is
`E[X−clip₂(X)] = E[(Z−1)₊] − E[(Z−3)₊] > 0`
by symmetry and positive Gaussian mass above one. The bounded sample mean converges to the clipped expectation and noise scale 4/n vanishes. The post-transport χ² therefore tends to a strictly positive constant. Probe P checks the persistent term in the upper bound. This counterexample targets the comment, not the finite inequality or a growing-radius procedure. Require the third term `(2/t) exp(−t²/4) 2^(d/2)` to vanish too, and prove a sequence result for a suitable radius. T1475 uses growing clips. Its logarithmic factor must also be controlled when privacy parameters vary.

L15327 also risks confusing metrics. The large-cloud 4.8 floor is ambient W₁. It cannot be a uniform static linear-IPM floor over the indicated ball (probe R). For the norm-ten example compare the IPM upper bound to the static threshold at the same M.

## Narrower findings

### P2-1 · Closed at guarded interfaces

**L5810–5824, 14236–14250, 15338–15478.** The raw real-valued W₁ and pivot remain totalized. A and G reproduce those edge cases. The new first-moment predicate includes probability, and the well-definedness theorem gives nonempty bounded test values, nonnegativity, symmetry and self-distance zero. The minimax proof derives norm integrability from coordinate integrability. Positive projected variance guards the pivot equivalence, and the divided collapse theorem requires a.s. positive denominators. A2 and G2 exclude the old inputs. Use these guarded statements in downstream applications.

### P2-2 · Partial, independent audit corollaries succeed

**L6459–6626, 7080 onward, 15480–15937 vs T1277–1289, 1314–1326.** The new randomized theorem bounds expected mass on an event by the probability of at least one hit. Its type contains no Gaussian shift, mean IPM, accuracy premise or exponential threshold. It lacks weight measurability, so the real integral may default to zero outside the intended domain. This is a different result from the randomized barrier in the mapping. Probe O derives the required exp(‖μ‖²/8) threshold from the deterministic result by integrating its uniform lower bound under explicit integrability. The existing KL identity gives exp(KL/4). Include that corollary.

The Gaussian W₂ coupling equality is genuine. The centered-ball and Chernoff estimates are present. L15883 bounds expressions for **one** center at a time. Probe T supplies the missing finite maximum and sum argument, proving both advertised weaker W₁ inequalities for arbitrary normalized nonnegative clouds. These are compiled audit corollaries, outside the target file.

**Additional TeX correction.** T1321–1325 and T1498 treat rounded values as strict lower bounds. For the displayed supremum the strict claims are false. This does not refute a larger lower bound on actual W₁ by another argument.

| M | Maximizing radius bracket | Enclosure of displayed supremum | Safe strict floor |
|---:|---:|---:|---:|
| 268000 | [6.4953, 6.4955] | (6.38745, 6.38765) | 6.38 |
| 10¹² | [5.1673, 5.1675] | (5.09846, 5.09867) | 5.09 |

Set x=r²/2 and let F be the Gamma(50,1) CDF with density f. For g(r)=r(1−MF(x)), g′=1−M(F+2xf). The x derivative of F+2xf is (101−2x)f, positive up to r=10. Beyond 10, MF>1 so g is negative. The rational check below brackets the unique maximum by derivative signs. For endpoints a,b it bounds g from below at a and above by b(1−MF(a²/2)). It encloses exp(x) between its degree-150 sum S and S plus a geometric bound on the remaining terms. This is an independent exact-rational computation, not a Lean theorem. The Lean floors 5.8 and 4.8 are unaffected.

### P2-3 · Partial, informative witness mislabeled

**L15949–16188, 16570–16699.** Randomized response proves unequal laws and both privacy properties. The two split witnesses use concrete adaptive sign choices. The private risk witness calls the actual minimax theorem. The new shard control distinguishes the explicit empty and singleton size laws but does not derive them by mapping the split kernel. The single-table Gaussian control proves strict loss of coverage at the same cutoff.

**L16033–16045 is a direct mismatch.** The comment claims the Bayes MSE of privateMeanMech 20 1 under a cosine prior. The proof chooses r=1/2 and proves numerical inequalities. It never uses a mechanism, a prior integral or the contraction theorem. The older L7499 witness has inactive weight. Provide an actual risk integral, establish rJ<1 and apply contraction to that same estimator. The clamped theorem requires bounded estimates, so distinguish clamped and raw output.

### P2-4 · Closed as documented erratum

**L111–115, 16191–16204 vs T1225–1236.** With r=4, J=λ=1 and κ=0 the normalized unrestricted square is 1/4 while the positive part is zero. The weight proof chooses the positive part before squaring. I independently re-ran I. The source remains unchanged.

### P2-5 · Closed as documented erratum

**L116–119, 16212–16374 vs T1285.** N(1,1) and the point mass at one have identical means but W₁>1/2. This suffices to refute the metric implication. The declaration proves the strict inequality, not the exact value quoted in the comment. The point mass is a metric counterexample, not itself an i.i.d. static-pool algorithm. The direction needed to transfer a necessary condition is IPM ≤ W₁.

## Probe ledger and reproducibility

Both independent probe files compiled with exit 0, zero errors and zero warnings. All original examples were extracted unchanged from Round 1 Appendix A. A successful old probe may demonstrate a surviving behavior in a component. The follow-up tests determine whether that behavior reaches the revised claim.

| Probe | Result |
|---|---|
| A, A2 | Distance to zero measure still totalizes to zero. The first-moment predicate rejects zero. |
| B | Even empty adjacency cannot make a zero output a ProbFDP law. |
| C, C2 | Value filtering cannot separate duplicates. Occurrence splitting has strictly positive singleton probability for every interior p. |
| D, D2 | The algebraic identity still holds under zero measure. The conditional expectation theorem requires probability. |
| E, E2 | Free-risk arithmetic remains possible in the helper. The private minimax witness implies strictly positive actual risk. |
| F, F2 | Abstract negative Schur residual still elaborates. Actual integrable moments with those blocks imply False. |
| G, G2 | Equal estimates still give pivot zero and fail the positive variance guard. |
| H | Zero-round transcript is a legitimate probability law. |
| I | Unrestricted squaring still fails at the original parameters. |
| J | The private mean mechanism cannot output zero measure. |
| K | A nonzero first shift violates zero pathwise budget. |
| L–N | Different separated supports can have nonseparated difference. Singular Hotelling data give zero even for B=3>2. Linearization accepts algebraic inputs alone. |
| O–Q | Randomized mean-IPM threshold derived. Fixed clipping term stays positive. Zero base makes convergence vacuous. |
| R–T | Uniform static weights contradict a uniform 4.8 IPM reading. A nonconstant two-coordinate firewall instantiates. Both numerical W₁ corollaries compile. |

For a fresh run, from the project root save the checker below as AuditSuffix.lean, the original Round 1 Appendix A probe block as Probes.lean, and the additional block below as Extra.lean, all in a fresh temporary directory P. The import name P17Astra is intentional. The independent enumeration uses the Round 1 checker algorithm on the current bytes.

```bash
export PATH="$HOME/.elan/bin:$PATH"
F=DPTheory/Papers/Paper17_SyntheticInference.lean
cat "$F" "$P/AuditSuffix.lean" > "$P/P17Astra.lean"
cmp -n "$(stat -c%s "$F")" "$F" "$P/P17Astra.lean"
lake env lean -R "$P" -o "$P/P17Astra.olean" "$P/P17Astra.lean" > "$P/sweep.log"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean "$1/Probes.lean" && lean "$1/Extra.lean"' _ "$P"
```

<details>
<summary>Independent checker</summary>

```lean



open Lean Elab Command in
run_cmd do
  let e ← getEnv
  let mut n : Nat := 0
  for (k,v) in e.constants.toList do
    if (e.getModuleIdxFor? k).isSome then continue
    let a ← liftCoreM (Lean.collectAxioms k)
    logInfo m!"ASTRA {k} {a}"
    n := n+1
    if v.isUnsafe || v.isPartial || Lean.isExtern e k || (Lean.Compiler.getImplementedBy? e k).isSome || a.any (fun x => ! #[`propext, `Classical.choice, `Quot.sound].contains x) then throwError "bad {k}"
    match v with
    | .axiomInfo _ | .opaqueInfo _ => throwError "bad {k}"
    | _ => pure ()
  logInfo m!"TOTAL {n}"


```

</details>

<details>
<summary>Additional Lean probes</summary>

```lean
import P17Astra
open MeasureTheory ProbabilityTheory DPTheory DPTheory.Paper17 Filter Set
open scoped ENNReal Topology

-- A2, D2
example : ¬ HasFiniteFirstMoment (0 : Measure (Fin 1 → ℝ)) := by
  intro h
  have hh := h.1.measure_univ
  simp at hh

example : ¬ IsProbabilityMeasure (0 : Measure Unit) := by
  intro h
  have hh := h.measure_univ
  simp at hh

-- C2
example {p : ℝ} (hp : 0 < p) (h1 : p < 1) :
    letI : MeasurableSpace (Multiset Unit × Multiset Unit) := ⊤
    0 < (bernoulliSplitMultiset (p := p) ⟨hp.le,h1.le⟩ (() ::ₘ () ::ₘ (0 : Multiset Unit))
      {st | st.2.card = 1}).toReal := by
  let : MeasurableSpace (Multiset Unit × Multiset Unit) := ⊤
  change 0 < (bernoulliSplitMultiset (p := p) ⟨hp.le,h1.le⟩ (() ::ₘ () ::ₘ (0 : Multiset Unit))
      {st | st.2.card = 1}).toReal
  rw [bernoulliSplitMultiset_duplicate_card_one]
  exact mul_pos (mul_pos (by norm_num) hp) (sub_pos.mpr h1)

-- E2
example : 0 < minimaxW1Risk (privateMeanMech (n := 10000) (d := 100) 40 1)
    (fun m => gaussianVecMeasure m 1) 10 := by
  refine lt_of_lt_of_le ?_ witness_theorem3_part1_minimax_W1_end_to_end
  apply ENNReal.ofReal_pos.mpr
  have hx : 0 < Real.exp ((1 : ℝ) ^ 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  positivity

-- F2
example {X : Type*} [MeasurableSpace X] (Q : Measure X) (s b : X → Fin 1 → ℝ)
    (hb : ∀ i j, Integrable (fun x => b x i * b x j) Q)
    (hc : ∀ i j, Integrable (fun x => s x i * b x j) Q)
    (hs : ∀ i j, Integrable (fun x => s x i * s x j) Q)
    (hg : gramMat Q b = 1) (hm : scoreMat Q s = 1)
    (h : crossMat Q s b = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) : False := by
  have hn := (rhoUnrep_eq_schur Q s b hb hc hs (by simp [hg])).2.2.1
  norm_num [hg,hm,h,Matrix.trace,Matrix.mul_apply] at hn

-- G2
example : ¬ 0 < quadForm (sBet (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ℝ))) (fun _ => 1) := by
  norm_num [quadForm,sBet,ensembleMean,Fin.sum_univ_two]

-- L
example :
    let a : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 1 else 0
    let b : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 1 then 1 else 0
    IsBMinSep 2 a ∧ IsBMinSep 2 b ∧ ¬ IsBMinSep 2 (a-b) := by
  intro a b
  refine ⟨?_,?_,?_⟩
  · intro i j hij hi hj
    fin_cases i <;> fin_cases j <;> simp [a] at *
  · intro i j hij hi hj
    fin_cases i <;> fin_cases j <;> simp [b] at *
  · intro h
    have hh := h 0 1 (by decide) ⟨0, by norm_num [a,b]⟩ ⟨0, by norm_num [a,b]⟩
    exact (by decide : ¬ 2 ≤ Int.natAbs (((0 : Fin 2).1 : ℤ) - (1 : Fin 2).1)) hh

-- M. Nonzero dimension, B > p, degenerate covariance
example : hotellingF (fun _ : Fin 3 => fun _ : Fin 2 => (1 : ℝ)) 0 = 0 := by
  have hz : Matrix.of (sBet (fun _ : Fin 3 => fun _ : Fin 2 => (1 : ℝ))) = 0 := by
    ext i j
    norm_num [sBet,ensembleMean]
  simp [hotellingF,hotellingT2,hz,dotProd]

-- N. Even without any score map, take s = -u for arbitrary u
example (u : Fin 1 → ℝ) :
    l2Norm (u - 0 - (-((1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec (-u)))) / Real.sqrt 1 ≤
    1 * (0 * l2Norm (u - 0) / Real.sqrt 1 + (0 / 2) * l2Norm (u - 0) ^ 2 / Real.sqrt 1) := by
  exact (mEstimator_studentized_linearization u 0 (-u) 0 1 1 1
    (C_inv := 1) (hErr := 0) (M := 0) (lMin := 1) zero_le_one one_pos
    (by simp) (by simp) (by simp) (by simp [l2Norm_zero]) (by simp [l2Norm_zero])).2

-- O. Random seed extension using the deterministic theorem
example {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {M d : ℕ} (hM : 1 ≤ M) {μ : Fin d → ℝ} (hμ : μ ≠ 0)
    (w : Ω → (Fin M → Fin d → ℝ) → Fin M → ℝ)
    (hn : ∀ ξ z j, 0 ≤ w ξ z j) (hs : ∀ ξ z, ∑ j, w ξ z j = 1)
    (hi : ∀ ξ, Integrable (fun z => ipmLin (gaussianVecMeasure μ 1) (staticReweightMeasure z (w ξ z)))
      (Measure.pi fun _ : Fin M => gaussianVecMeasure 0 1))
    (ho : Integrable (fun ξ => ∫ z, ipmLin (gaussianVecMeasure μ 1) (staticReweightMeasure z (w ξ z))
      ∂(Measure.pi fun _ : Fin M => gaussianVecMeasure 0 1)) ν) :
    (∫ ξ, ∫ z, ipmLin (gaussianVecMeasure μ 1) (staticReweightMeasure z (w ξ z))
        ∂(Measure.pi fun _ : Fin M => gaussianVecMeasure 0 1) ∂ν) ≤ l2Norm μ / 2 →
    Real.exp (l2NormSq μ / 8) ≤ (M : ℝ) := by
  intro half
  have h := integral_mono (integrable_const (l2Norm μ - Real.sqrt (2 * Real.log (M : ℝ)))) ho
    (fun ξ => (theorem3_part2_static_reweighting_barrier hM hμ (w ξ) (hn ξ) (hs ξ) (hi ξ)).2.2.1)
  rw [integral_const,probReal_univ,one_smul] at h
  have ht := h.trans half
  have hb : l2Norm μ / 2 ≤ Real.sqrt (2 * Real.log (M : ℝ)) := by linarith
  have hsq := pow_le_pow_left₀ (div_nonneg (l2Norm_nonneg μ) (by norm_num)) hb 2
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg hM1)), div_pow,
    show l2Norm μ ^ 2 = l2NormSq μ from Real.sq_sqrt (l2NormSq_nonneg μ)] at hsq
  exact (Real.exp_le_exp.mpr (by linarith : l2NormSq μ / 8 ≤ Real.log (M : ℝ))).trans_eq
    (Real.exp_log (by linarith))

-- P. Positive fixed clipping term, even as the sampling and privacy errors decrease
example (n : ℕ) :
    0 < (2 / (1 : ℝ)) * Real.exp (-(1 ^ 2) / 4) * Real.sqrt 2 ∧
    (2 / (1 : ℝ)) * Real.exp (-(1 ^ 2) / 4) * Real.sqrt 2 ≤
    Real.sqrt ((1 : ℝ) / n) + (2 * 2 / ((n : ℝ) * 1)) * Real.sqrt 1 +
    (2 / (1 : ℝ)) * Real.exp (-(1 ^ 2) / 4) * (Real.sqrt 2) ^ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [pow_one]
  exact le_add_of_nonneg_left (by positivity)

-- Q. Vacuous base for the custom convergence predicate
example (X : ℕ → Unit → ℝ) (x : ℝ) : TendstoInProb (0 : Measure Unit) X x := by
  intro ε _
  simp

-- R. Uniform static cloud under a small shift
example {M : ℕ} (hM : 100 ≤ M) (μ : Fin 100 → ℝ) (hμ : l2Norm μ ≤ 1) :
    (∫ z, ipmLin (gaussianVecMeasure μ 1) (staticReweightMeasure z (fun _ => 1 / (M : ℝ)))
      ∂(Measure.pi fun _ : Fin M => gaussianVecMeasure 0 1)) < (48 / 10 : ℝ) := by
  have hh := (theorem3_part3_particles_ipm_upper (M := M) (by omega) μ 0).2.2
  have hm : (100 : ℝ) ≤ M := by exact_mod_cast hM
  have hl : Real.sqrt ((100 : ℝ) / M) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by rw [one_pow]; exact div_le_one_of_le₀ hm (by positivity)⟩
  have he : l2Norm (0 - μ) = l2Norm μ := by simp [l2Norm,l2NormSq]
  simp only [transportedCloud, add_zero, he] at hh
  exact hh.trans_lt (by linarith)

-- S. Vector mechanism, one round, two coordinates, unit budget, nonconstant raw data
example :
    let φ : ∀ k : Fin 1, Bool → (Fin (k.1 * 2) → ℝ) → Fin 2 → ℝ :=
      fun _ x _ r => if x && decide (r = 0) then 1 else 0
    let v : ∀ k : Fin 1, Multiset Bool → (Fin (k.1 * 2) → ℝ) → Fin 2 → ℝ :=
      fun k D h r => (D.map (fun x => clippedRecordContrib φ 0 (fun _ _ _ => 1)
        (fun _ _ _ => true) k x h r)).sum / (1 : ℝ)
    ProbFDP (firewallMeasureKernel (by decide : 0 < 2) 1 (fun _ _ => 1) v)
      AddRemoveAdj (gaussianTradeoff (1 * 1 / (1 * 1))) := by
  intro φ v
  refine theorem1_part1_firewall_addRemove_probFDP (K := 1) (m := 2) (n := 1) (b := 1)
    (Γ := 1) (M := 1) (σ := 1) (by decide) (by decide) one_pos zero_le_one zero_le_one
    (fun _ _ => 1) ?_ ?_ φ 0 (fun _ _ _ => 1) (fun _ _ _ => true)
    (fun k _ _ => if k = 0 then 1 else 0) ?_ ?_ ?_ ?_ ?_
  · intro i j _
    fin_cases i; fin_cases j; decide
  · intro j; norm_num [colNormSq]
  · intros; simp
  · intro k x t; fin_cases k; norm_num
  · intro k x t; fin_cases k; norm_num
  · intro x t i j h
    exact (h (Subsingleton.elim _ _)).elim
  · intro k x r
    dsimp only [clippedRecordContrib, φ, Pi.zero_apply]
    exact measurable_const

-- T. Turn a uniform one-ball estimate into a W1 floor for arbitrary clouds
lemma floorFromBalls {M : ℕ} (hm : 1 ≤ M) (μ : Fin 100 → ℝ)
    (a : Fin M → Fin 100 → ℝ) (w : Fin M → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    {r y : ℝ} (hr : 0 < r)
    (h : ∀ c, y < r * (1 - (M : ℝ) *
      ((gaussianVecMeasure μ 1) {x | l2Norm (x - c) ≤ r}).toReal)) :
    y < wasserstein1 (gaussianVecMeasure μ 1) (staticReweightMeasure a w) := by
  let f := fun j => ((gaussianVecMeasure μ 1) {x | l2Norm (x - a j) ≤ r}).toReal
  have : Nonempty (Fin M) := ⟨⟨0, hm⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hh : ∑ j, ((gaussianVecMeasure μ 1) {x | l2Norm (x - a j) < r}).toReal ≤
      (M : ℝ) * f i := by
    calc
      _ ≤ ∑ _j : Fin M, f i := Finset.sum_le_sum fun j hj =>
        le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono
          (show {x | l2Norm (x - a j) < r} ⊆ {x | l2Norm (x - a j) ≤ r} from
            fun x hx => (show l2Norm (x - a j) < r from hx).le))) (hi j hj)
      _ = _ := by simp
  exact ((h (a i)).trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left hh 1) hr.le)).trans_le
    (remark4_discrete_W1_ball_lower_bound hm _ (gaussianVecMeasure_one_l2Norm_integrable μ) a hw hs hr)

example (μ : Fin 100 → ℝ) (a : Fin 270000 → Fin 100 → ℝ) (w : Fin 270000 → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) :
    58 / 10 < wasserstein1 (gaussianVecMeasure μ 1) (staticReweightMeasure a w) :=
  floorFromBalls (by decide) μ a w hw hs (r := 6) (by norm_num)
    (fun c => by simpa using (remark4_d100_numerical_floor μ c).1)

example (μ : Fin 100 → ℝ) (a : Fin (10^12) → Fin 100 → ℝ) (w : Fin (10^12) → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) :
    48 / 10 < wasserstein1 (gaussianVecMeasure μ 1) (staticReweightMeasure a w) :=
  floorFromBalls (by decide) μ a w hw hs (r := 5) (by norm_num)
    (fun c => (remark4_d100_numerical_floor μ c).2)

```

</details>

<details>
<summary>Remark 4 rational calculation</summary>

```python
from fractions import Fraction as Q
def bounds(r):
    x=r*r/2
    t=S=Q(1)
    for k in range(1,151):
        t=t*x/k
        S+=t
        if k==49: A=S
        if k==50: B=100*t
    U=S+t*x/(151-x)
    return 1-A/S, 1-A/U, B/U, B/S
for M,a,b,y in [(268000,64953,64955,639),(10**12,51673,51675,510)]:
    a,b,y=Q(a,10000),Q(b,10000),Q(y,100)
    L,H,l,h=bounds(a)
    F,G,f,g=bounds(b)
    assert M*(H+h)<1<M*(F+f)
    assert M*bounds(Q(10))[0]>1
    assert b*(1-M*L)<y
    print(M,float(a*(1-M*H)),float(b*(1-M*L)))

```

</details>

## Independent inventory

P = propext, C = Classical.choice, Q = Quot.sound, 0 = empty. Strip DPTheory.Paper17. and, for private names, the leading _private.P17Astra.0. The entry marked _root_ is outside the paper namespace. Public here means no private name prefix.

<details>
<summary>All 818 local declarations and transitive axiom sets</summary>

```text
private PCQ adaptiveGaussKernel.match_1.eq_1
private PCQ adaptiveGaussKernel.match_1.eq_2
private PCQ adaptiveGaussKernel.match_1.splitter
private PCQ adaptiveGaussKernel_complex_martingale.match_1_1
private PCQ adaptiveGaussKernel_eq_withDensity.match_1_1
private PCQ bandMF_b2_example._proof_1_1
private PCQ bandMF_b2_example.match_1_2
private PCQ bandMF_norm_attained.match_1_1
private PCQ bandMF_norm_sq_eq._proof_1_1
private 0   bernoulliSplitList.match_1.eq_1
private 0   bernoulliSplitList.match_1.eq_2
private 0   bernoulliSplitList.match_1.splitter
private P   bernoulliSplitMultiset_duplicate_card_one._simp_1_1
private PCQ canonicalQ_Ici_of_pos._simp_1_1
private P   canonicalQ_Ici_of_pos._simp_1_2
private P   canonicalQ_Ioi._simp_1_1
private P   canonicalQ_Ioi._simp_1_2
private P   canonicalQ_Ioi._simp_1_3
private P   canonicalQ_Ioi._simp_1_4
private P   canonicalQ_singleton_eq_zero._simp_1_1
private P   canonicalQ_singleton_eq_zero._simp_1_2
private P   cochran_mean_var_indep._simp_1_10
private P   cochran_mean_var_indep._simp_1_4
private P   cochran_mean_var_indep._simp_1_5
private P   cochran_mean_var_indep._simp_1_6
private P   cochran_mean_var_indep._simp_1_7
private P   cochran_mean_var_indep._simp_1_8
private PCQ cochran_mean_var_indep._simp_1_9
private PCQ cochran_mean_var_indep.match_1_1
private P   cosinePriorDensity_integral_eq_one._simp_1_1
private P   cosinePriorDensity_integral_eq_one._simp_1_2
private P   cosinePriorDensity_integral_eq_one._simp_1_3
private P   cosinePriorDensity_integral_eq_one._simp_1_4
private P   cosinePriorDensity_integral_eq_one._simp_1_5
private PCQ cosinePriorDensity_integral_eq_one._simp_1_6
private P   cosinePriorDensity_integral_eq_one._simp_1_7
private PCQ cosinePriorDensity_integral_eq_one._simp_1_8
private P   cosinePriorMeasure_ae_Ioo._simp_1_2
private PCQ cosinePriorMeasure_ae_Ioo._simp_1_3
private P   cosinePriorMeasure_ibp._simp_1_1
private P   cosinePriorMeasure_ibp._simp_1_10
private PCQ cosinePriorMeasure_ibp._simp_1_2
private P   cosinePriorMeasure_ibp._simp_1_4
private P   cosinePriorMeasure_ibp._simp_1_5
private P   cosinePriorMeasure_ibp._simp_1_6
private P   cosinePriorMeasure_ibp._simp_1_7
private P   cosinePriorMeasure_ibp._simp_1_8
private PCQ cosinePriorMeasure_ibp._simp_1_9
private P   cosinePrior_fisherInfo_eq._simp_1_1
private P   cosinePrior_fisherInfo_eq._simp_1_2
private P   cosinePrior_fisherInfo_eq._simp_1_3
private P   cosinePrior_fisherInfo_eq._simp_1_4
private P   cosinePrior_fisherInfo_eq._simp_1_5
private PCQ cosinePrior_fisherInfo_eq._simp_1_6
private P   cosinePrior_fisherInfo_eq._simp_1_7
private PCQ cosinePrior_fisherInfo_eq._simp_1_8
private P   cosinePrior_fisherInfo_from_score._simp_1_1
private PCQ cosinePrior_fisherInfo_from_score._simp_1_10
private P   cosinePrior_fisherInfo_from_score._simp_1_11
private PCQ cosinePrior_fisherInfo_from_score._simp_1_2
private P   cosinePrior_fisherInfo_from_score._simp_1_5
private P   cosinePrior_fisherInfo_from_score._simp_1_6
private P   cosinePrior_fisherInfo_from_score._simp_1_7
private P   cosinePrior_fisherInfo_from_score._simp_1_8
private P   cosinePrior_fisherInfo_from_score._simp_1_9
private P   cosinePrior_ibp._simp_1_1
private P   cosinePrior_ibp._simp_1_2
private P   cosinePrior_ibp._simp_1_3
private P   cosinePrior_ibp._simp_1_4
private P   cosinePrior_ibp._simp_1_5
private PCQ cosinePrior_ibp._simp_1_6
private P   cosinePrior_ibp._simp_1_7
private P   cosinePrior_score_eq_neg_deriv_div._simp_1_1
private P   cosinePrior_score_eq_neg_deriv_div._simp_1_2
private P   cosinePrior_score_eq_neg_deriv_div._simp_1_3
private P   cosinePrior_score_eq_neg_deriv_div._simp_1_4
private P   cosinePrior_score_eq_neg_deriv_div._simp_1_5
private PCQ cosinePrior_score_eq_neg_deriv_div._simp_1_6
private P   cosinePrior_score_eq_neg_deriv_div._simp_1_7
private P   disk_in_square_gaussian._simp_1_3
private P   disk_in_square_gaussian._simp_1_4
private P   disk_in_square_gaussian._simp_1_5
private P   disk_in_square_gaussian._simp_1_6
private P   disk_in_square_gaussian._simp_1_7
private PCQ disk_in_square_gaussian._simp_1_8
private P   disk_in_square_gaussian._simp_1_9
private PCQ disk_in_square_gaussian.match_1_1
private PCQ ensemble_limit_pivot_law_eq._proof_1_1
private PCQ ensemble_limit_pivot_law_eq._simp_1_10
private P   ensemble_limit_pivot_law_eq._simp_1_11
private P   ensemble_limit_pivot_law_eq._simp_1_5
private P   ensemble_limit_pivot_law_eq._simp_1_6
private P   ensemble_limit_pivot_law_eq._simp_1_7
private P   ensemble_limit_pivot_law_eq._simp_1_8
private P   ensemble_limit_pivot_law_eq._simp_1_9
private PCQ ensemble_limit_pivot_law_eq.match_1_12
private PCQ ensemble_limit_pivot_law_eq.match_1_2
private PCQ example1_d100_joint_separation_aux._proof_1_1
private PCQ example1_d100_joint_separation_aux._proof_1_2
private PCQ fairSign_Z_plus_U_exact_moments.match_1_1
private PCQ fairSign_Z_plus_U_exact_moments.match_1_3
private PCQ filter_budget_telescoping._proof_1_1
private PCQ filter_budget_telescoping._proof_1_2
private PCQ filter_budget_telescoping._proof_1_3
private P   gaussianReal_Iic_eq_stdNormalCDF._simp_1_1
private P   gaussianReal_Iic_eq_stdNormalCDF._simp_1_2
private P   gaussianReal_Iic_eq_stdNormalCDF._simp_1_3
private PCQ gaussianReal_abs_le._simp_1_1
private PCQ gaussianReal_anderson_strict._simp_1_1
private P   gaussianReal_anderson_strict._simp_1_2
private P   gaussianReal_laplace_sq._simp_1_1
private P   gaussianReal_laplace_sq._simp_1_2
private P   gaussianReal_laplace_sq._simp_1_3
private P   gaussianReal_laplace_sq._simp_1_4
private P   gaussianReal_laplace_sq._simp_1_5
private PCQ gaussianReal_laplace_sq._simp_1_6
private P   gaussianReal_laplace_sq._simp_1_7
private PQ  gaussianSampleMeasure_eq_withDensity._simp_1_1
private PCQ gaussianSampleMeasure_eq_withDensity._simp_1_2
private PQ  gaussianVecMeasure_ac_and_rnDeriv._simp_1_1
private PCQ gaussianVecMeasure_ac_and_rnDeriv._simp_1_2
private PQ  gaussianVecMeasure_eq_withDensity._simp_1_1
private PCQ gaussianVecMeasure_eq_withDensity._simp_1_2
private PCQ gaussianVecMeasure_map_dotProd._simp_1_1
private PCQ gaussian_max_exp_bound._proof_1
private PCQ gronwall_ode_W1_coupling_bound._simp_1_1
private P   gronwall_ode_transport_bound._simp_1_1
private P   gronwall_ode_transport_bound._simp_1_2
private P   gronwall_ode_transport_bound._simp_1_3
private P   gronwall_ode_transport_bound._simp_1_4
private P   gronwall_ode_transport_bound._simp_1_5
private PCQ gronwall_ode_transport_bound._simp_1_6
private P   gronwall_ode_transport_bound._simp_1_7
private PCQ isProbabilityMeasure_adaptiveGaussKernel.match_1_1
private 0   isProbabilityMeasure_bernoulliSplitList.match_1_1
private PCQ lemma1_fvt_chiSq_contraction._simp_1_1
private PCQ lemma1_fvt_chiSq_contraction._simp_1_2
private PCQ lemma1_fvt_chiSq_contraction._simp_1_3
private P   lemma1_weight_optimization._simp_1_1
private P   lemma1_weight_optimization._simp_1_2
private P   lemma1_weight_optimization._simp_1_3
private P   lemma1_weight_optimization._simp_1_4
private P   lemma1_weight_optimization._simp_1_5
private PCQ lemma1_weight_optimization._simp_1_6
private P   lemma1_weight_optimization._simp_1_7
private PQ  lsObjectiveQ_eq_trace_expand._simp_1_1
private P   measurable_canonicalInv._simp_1_1
private P   measurable_canonicalInv._simp_1_2
private P   measurable_canonicalInv._simp_1_3
private P   measurable_canonicalInv._simp_1_5
private P   measurable_canonicalInv._simp_1_6
private P   measurable_canonicalInv._simp_1_7
private P   negative_single_table_ci_undercoverage._simp_1_1
private P   negative_single_table_ci_undercoverage._simp_1_2
private PCQ p17_rawBar_sq_int._proof_1_1
private PCQ privateMeanMech_probFDP._proof_1_1
private PCQ privateMeanMech_probFDP._proof_1_4
private P   prop1_part1_singular_gram_seq_counterexample._simp_1_1
private P   prop1_part1_singular_gram_seq_counterexample._simp_1_2
private P   prop1_part1_singular_gram_seq_counterexample._simp_1_3
private P   prop1_part1_singular_gram_seq_counterexample._simp_1_4
private P   prop1_part1_singular_gram_seq_counterexample._simp_1_5
private PCQ prop1_part1_singular_gram_seq_counterexample._simp_1_6
private P   prop1_part1_singular_gram_seq_counterexample._simp_1_7
private PCQ prop1_part2_collapsed_Z_plus_U_model.match_1_1
private PCQ prop1_part2_collapsed_Z_plus_U_model.match_1_3
private PCQ prop1_part2_heteroskedastic_OLS_model.match_1_1
private PCQ prop1_part2_heteroskedastic_OLS_model.match_1_3
private PCQ remark2_contrast_only_bias_insufficient._proof_1_1
private PCQ remark3_slow_derivative_drift._proof_1_1
private PCQ remark3_slow_derivative_drift._proof_1_2
private PCQ remark4_gaussian_centered_ball_le._proof_1_7
private PCQ remark4_gaussian_centered_ball_le._proof_1_8
private PCQ remark4_gaussian_centered_ball_le._proof_1_9
private P   remark4_gaussian_centered_ball_le._simp_1_1
private P   remark4_gaussian_centered_ball_le._simp_1_2
private P   remark4_gaussian_centered_ball_le._simp_1_3
private P   remark4_gaussian_centered_ball_le._simp_1_4
private PCQ remark4_gaussian_centered_ball_le.match_1_5
private PCQ remark4_gaussian_chiSq_chernoff._simp_1_2
private PQ  rhoUnrep_eq_schur._simp_1_4
private PQ  rhoUnrep_eq_schur._simp_1_5
private PCQ sampleVar_pos_ae._proof_1_1
private PCQ sampleVar_pos_ae._proof_1_2
private P   sampleVar_pos_ae._simp_1_3
private 0   sampleVar_pos_ae.match_1_4
private PCQ studentPivot_gaussian_limit_eq._proof_1_1
private PQ  studentPivot_smul_pos._simp_1_1
private P   studentT_coverage_strictAnti_scale._simp_1_1
private P   studentT_coverage_strictAnti_scale._simp_1_2
private P   studentT_coverage_strictAnti_scale._simp_1_7
private P   studentT_coverage_strictAnti_scale._simp_1_8
private PCQ studentT_coverage_strictAnti_scale.match_1_3
private PCQ studentT_coverage_strictAnti_scale.match_1_5
private P   tendstoInProb_prodMk._simp_1_1
private P   tendstoInProb_prodMk._simp_1_2
private P   tendstoInProb_table_of_entries._simp_1_1
private PCQ theorem1_part1_adaptiveGaussFilter_probFDP._proof_1_1
private PCQ theorem1_part1_adaptiveGaussFilter_probFDP._proof_1_2
private PCQ theorem1_part1_firewall_addRemove_probFDP._proof_1_4
private P   theorem1_part1_firewall_addRemove_probFDP._simp_1_10
private P   theorem1_part1_firewall_addRemove_probFDP._simp_1_11
private P   theorem1_part1_firewall_addRemove_probFDP._simp_1_12
private P   theorem1_part1_firewall_addRemove_probFDP._simp_1_13
private P   theorem1_part1_firewall_addRemove_probFDP._simp_1_14
private PCQ theorem1_part1_firewall_addRemove_probFDP._simp_1_15
private P   theorem1_part1_firewall_addRemove_probFDP._simp_1_16
private PCQ theorem1_part1_firewall_addRemove_probFDP.match_1_6
private PCQ theorem1_part1_firewall_replace_probFDP._proof_1_4
private PCQ theorem1_part1_firewall_replace_probFDP._proof_1_8
private PCQ theorem1_part1_firewall_replace_probFDP._proof_1_9
private P   theorem1_part1_firewall_replace_probFDP._simp_1_12
private P   theorem1_part1_firewall_replace_probFDP._simp_1_13
private P   theorem1_part1_firewall_replace_probFDP._simp_1_14
private P   theorem1_part1_firewall_replace_probFDP._simp_1_15
private P   theorem1_part1_firewall_replace_probFDP._simp_1_16
private PCQ theorem1_part1_firewall_replace_probFDP._simp_1_17
private P   theorem1_part1_firewall_replace_probFDP._simp_1_18
private PCQ theorem1_part1_firewall_replace_probFDP.match_1_10
private PCQ theorem1_part3_fixedSplit_joint_replace_probFDP._proof_1_3
private PCQ theorem1_part3_fixedSplit_joint_replace_probFDP._proof_1_4
private PCQ theorem1_part3_fixedSplit_joint_replace_probFDP._proof_1_5
private PCQ theorem1_part3_fixedSplit_joint_replace_probFDP._proof_1_6
private PCQ theorem1_part3_fixedSplit_joint_replace_probFDP._proof_1_7
private PCQ theorem1_part3_fixedSplit_joint_replace_probFDP._proof_1_8
private PCQ theorem1_part3_fixedSplit_joint_replace_probFDP._simp_1_1
private PCQ theorem1_part3_fixedSplit_joint_replace_probFDP._simp_1_2
private PCQ theorem1_part3_sampleSplit_replace_probFDP._proof_1_1
private PCQ theorem1_part3_sampleSplit_replace_probFDP._proof_1_2
private PCQ theorem1_part3_sampleSplit_replace_probFDP._proof_1_3
private PCQ theorem1_part3_sampleSplit_replace_probFDP._proof_1_4
private PCQ theorem1_part3_sampleSplit_replace_probFDP._proof_1_5
private PCQ theorem1_part3_sampleSplit_replace_probFDP._proof_1_6
private PCQ theorem2_part_a_exact_calibration_iff._proof_1_1
private PCQ theorem2_part_a_hotelling_F_reduction._proof_1_1
private P   theorem2_part_a_hotelling_F_reduction._simp_1_2
private P   theorem2_part_a_hotelling_F_reduction._simp_1_3
private P   theorem2_part_a_hotelling_F_reduction._simp_1_4
private P   theorem2_part_a_hotelling_F_reduction._simp_1_5
private P   theorem2_part_a_hotelling_F_reduction._simp_1_6
private PCQ theorem2_part_a_hotelling_F_reduction._simp_1_7
private P   theorem2_part_a_hotelling_F_reduction._simp_1_8
private PCQ theorem2_part_b_Z_plus_U_model._proof_1_1
private PCQ theorem2_part_b_mechanism1_overcoverage._proof_1_1
private P   theorem2_part_c_fixed_bias_collapse._simp_1_1
private P   theorem2_part_c_fixed_bias_collapse._simp_1_2
private P   theorem2_part_c_fixed_bias_collapse._simp_1_3
private P   theorem2_part_c_local_bias_undercoverage._simp_1_1
private P   theorem2_part_c_local_bias_undercoverage._simp_1_2
private P   theorem2_part_c_local_bias_undercoverage._simp_1_3
private P   theorem2_part_c_local_bias_undercoverage._simp_1_4
private P   theorem2_part_c_local_bias_undercoverage._simp_1_5
private PCQ theorem2_part_c_local_bias_undercoverage._simp_1_6
private P   theorem2_part_c_local_bias_undercoverage._simp_1_7
private P   theorem2_part_c_local_bias_undercoverage._simp_1_8
private P   theorem2_part_c_local_bias_undercoverage._simp_1_9
private PCQ theorem2_part_d_mech3_conditioning_blowup._proof_1_1
private PCQ theorem2_part_d_mech3_limit_ne_studentT._proof_1_1
private PCQ theorem2_part_d_mech3_limit_ne_studentT._proof_1_2
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_10
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_11
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_12
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_13
private PCQ theorem2_part_d_mech3_limit_ne_studentT._simp_1_14
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_3
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_8
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_9
private 0   theorem2_part_d_mech3_limit_ne_studentT.match_1_4
private PCQ theorem2_part_e_mechanism4_undercoverage._proof_1_1
private PCQ theorem3_part1_clamped_fvt.match_1_1
private PCQ theorem3_part1_clamped_fvt.match_1_3
private PCQ theorem3_part1_minimax_W1_end_to_end._proof_1_1
private PCQ theorem3_part1_minimax_W1_end_to_end._proof_1_2
private PCQ theorem3_part1_minimax_W1_end_to_end._proof_1_3
private PCQ theorem3_part1_minimax_W1_lower_bound._proof_1_1
private PCQ theorem3_part1_minimax_W1_lower_bound._proof_1_2
private PCQ theorem3_part1_minimax_W1_lower_bound._simp_1_3
private PCQ theorem3_part3_joint_private_transport_ipm_upper._proof_1_1
private PCQ theorem3_part3_joint_private_transport_ipm_upper._proof_1_2
private P   theorem3_part3_particles_ipm_upper._simp_1_2
private P   theorem3_part3_particles_ipm_upper._simp_1_3
private P   theorem3_part3_particles_ipm_upper._simp_1_4
private P   theorem3_part3_particles_ipm_upper._simp_1_5
private P   theorem3_part3_particles_ipm_upper._simp_1_6
private PCQ theorem3_part3_particles_ipm_upper._simp_1_7
private P   theorem3_part3_particles_ipm_upper._simp_1_8
private P   tradeoffFn_canonicalPair_eq._simp_1_1
private P   tradeoffFn_canonicalPair_eq._simp_1_10
private P   tradeoffFn_canonicalPair_eq._simp_1_11
private P   tradeoffFn_canonicalPair_eq._simp_1_14
private P   tradeoffFn_canonicalPair_eq._simp_1_15
private P   tradeoffFn_canonicalPair_eq._simp_1_16
private P   tradeoffFn_canonicalPair_eq._simp_1_17
private P   tradeoffFn_canonicalPair_eq._simp_1_18
private PCQ tradeoffFn_canonicalPair_eq._simp_1_19
private P   tradeoffFn_canonicalPair_eq._simp_1_2
private P   tradeoffFn_canonicalPair_eq._simp_1_20
private P   tradeoffFn_canonicalPair_eq._simp_1_21
private P   tradeoffFn_canonicalPair_eq._simp_1_22
private P   tradeoffFn_canonicalPair_eq._simp_1_23
private PCQ tradeoffFn_canonicalPair_eq._simp_1_24
private P   tradeoffFn_canonicalPair_eq._simp_1_25
private P   tradeoffFn_canonicalPair_eq._simp_1_28
private P   tradeoffFn_canonicalPair_eq._simp_1_3
private P   tradeoffFn_canonicalPair_eq._simp_1_8
private P   tradeoffFn_canonicalPair_eq._simp_1_9
private PCQ tradeoffFn_canonicalPair_eq.match_1_12
private PCQ tradeoffFn_canonicalPair_eq.match_1_26
private PCQ tradeoffFn_canonicalPair_eq.match_1_4
private PCQ tradeoffFn_canonicalPair_eq.match_1_6
private P   tradeoffFn_compProd_ge_tensor._simp_1_1
private P   tradeoffFn_compProd_ge_tensor._simp_1_10
private P   tradeoffFn_compProd_ge_tensor._simp_1_13
private P   tradeoffFn_compProd_ge_tensor._simp_1_14
private P   tradeoffFn_compProd_ge_tensor._simp_1_15
private P   tradeoffFn_compProd_ge_tensor._simp_1_2
private P   tradeoffFn_compProd_ge_tensor._simp_1_20
private P   tradeoffFn_compProd_ge_tensor._simp_1_21
private P   tradeoffFn_compProd_ge_tensor._simp_1_3
private P   tradeoffFn_compProd_ge_tensor._simp_1_4
private P   tradeoffFn_compProd_ge_tensor._simp_1_5
private P   tradeoffFn_compProd_ge_tensor._simp_1_6
private P   tradeoffFn_compProd_ge_tensor._simp_1_7
private P   tradeoffFn_compProd_ge_tensor._simp_1_8
private P   tradeoffFn_compProd_ge_tensor._simp_1_9
private PCQ tradeoffFn_compProd_ge_tensor.match_1_11
private PCQ tradeoffFn_compProd_ge_tensor.match_1_16
private PCQ tradeoffFn_compProd_ge_tensor.match_1_18
private P   tradeoffFn_gaussianReal_eq._simp_1_1
private P   tradeoffFn_gaussianReal_eq._simp_1_2
private P   tradeoffFn_gaussianReal_eq._simp_1_3
private P   tradeoffFn_gaussianReal_eq._simp_1_4
private P   tradeoffFn_gaussianReal_eq._simp_1_5
private PCQ tradeoffFn_gaussianReal_eq._simp_1_6
private P   tradeoffFn_gaussianReal_eq._simp_1_7
private P   tradeoffFn_gaussianVecMeasure_eq._simp_1_2
private P   tradeoffFn_gaussianVecMeasure_eq._simp_1_3
private P   tradeoffFn_gaussianVecMeasure_eq._simp_1_4
private P   tradeoffFn_gaussianVecMeasure_eq._simp_1_5
private P   tradeoffFn_gaussianVecMeasure_eq._simp_1_6
private PCQ tradeoffFn_gaussianVecMeasure_eq._simp_1_7
private P   tradeoffFn_gaussianVecMeasure_eq._simp_1_8
private PCQ wasserstein1_gaussianVec_one._simp_1_1
private PCQ wasserstein1_wellDefined_of_hasFiniteFirstMoment._simp_1_1
private PCQ witness_theorem1_part1_adaptiveGaussFilter._proof_1
private PCQ witness_theorem1_part1_adaptiveGaussFilter._proof_1_1
private P   witness_theorem1_part2_nonconstant_pureDP._simp_1_1
private PCQ witness_theorem3_part1_minimax_W1._simp_1_1
public  PCQ HasFiniteFirstMoment
public  PCQ HasFiniteFirstMoment.coord_integrable
public  PCQ IsBBandedLowerTri
public  PCQ IsBMinSep
public  PCQ ProbFDP.adaptive_compProd
public  PCQ ProbFDP.postprocess_bind
public  PCQ ProbFDP.postprocess_map
public  PCQ ProbPureDP.toProbFDP_gaussian
public  PCQ TendstoInProb
public  PCQ _root_.finProdFinEquiv.eq_1
public  PCQ abs_dotProd_le
public  PCQ abs_dotProd_le_l2Norm_mul
public  PCQ abs_integral_mul_le_sqrt_mul_sqrt
public  PCQ abs_integral_sub_le_sqrt_chiSq
public  PCQ ac_of_tradeoffFn_zero_ge_one
public  PCQ adaptiveGaussKernel
public  PCQ adaptiveGaussKernel._f
public  PCQ adaptiveGaussKernel._sunfold
public  PCQ adaptiveGaussKernel.eq_1
public  PCQ adaptiveGaussKernel.eq_2
public  PCQ adaptiveGaussKernel.eq_def
public  PCQ adaptiveGaussKernel.match_1
public  PCQ adaptiveGaussKernel.match_1.congr_eq_1
public  PCQ adaptiveGaussKernel.match_1.congr_eq_2
public  PCQ adaptiveGaussKernel_complex_martingale
public  PCQ adaptiveGaussKernel_complex_martingale._f
public  PCQ adaptiveGaussKernel_eq_withDensity
public  PCQ adaptiveGaussKernel_eq_withDensity._f
public  PCQ adaptiveMartingale
public  PCQ adaptiveMartingale.eq_1
public  PCQ adaptiveQuadVar
public  PCQ adaptiveQuadVar.eq_1
public  PCQ adaptiveQuadVar_nonneg
public  PCQ bandMF_b2_example
public  PCQ bandMF_norm_attained
public  PCQ bandMF_norm_sq_eq
public  PCQ bandMF_replace_norm_sq_le
public  PCQ bandMF_restrictedStrategyNorm_le
public  PCQ bernoulliBoolMeasure
public  PCQ bernoulliSplitList
public  PCQ bernoulliSplitList._f
public  PCQ bernoulliSplitList._sunfold
public  PCQ bernoulliSplitList.eq_1
public  PCQ bernoulliSplitList.eq_2
public  PCQ bernoulliSplitList.eq_def
public  0   bernoulliSplitList.match_1
public  0   bernoulliSplitList.match_1.congr_eq_1
public  0   bernoulliSplitList.match_1.congr_eq_2
public  PCQ bernoulliSplitList_perm
public  PCQ bernoulliSplitMultiset
public  PCQ bernoulliSplitMultiset.congr_simp
public  PCQ bernoulliSplitMultiset_cons
public  PCQ bernoulliSplitMultiset_duplicate_card_one
public  PCQ canonicalInv
public  PCQ canonicalInv.eq_1
public  PCQ canonicalInv_eval_eq
public  PCQ canonicalInv_mem_Icc
public  PCQ canonicalP
public  PCQ canonicalP.eq_1
public  PCQ canonicalQ
public  PCQ canonicalQ_Icc_zero
public  PCQ canonicalQ_Ici_of_pos
public  PCQ canonicalQ_Ioi
public  PCQ canonicalQ_singleton_eq_zero
public  PCQ chiSqDiv_add_one_eq_two_mul_sq
public  PCQ chiSqDiv_gaussianReal_one
public  PCQ chiSqDiv_gaussianVec_one
public  PCQ chiSqDiv_le_exp_sq_sub_one_of_gdp
public  PCQ chiSqDiv_le_of_tradeoffFn_ge
public  PCQ classical_van_trees_of_cs
public  PCQ clipL2
public  PCQ clipL2.eq_1
public  PCQ clippedMean
public  PCQ clippedMean.eq_1
public  PCQ clippedRecordContrib
public  PCQ cochran_mean_var_indep
public  PCQ cochran_mean_var_indep._proof_1
public  PCQ coe_nnL2NormSq
public  PCQ coe_nnSq
public  PCQ colNormSq
public  PCQ colNormSq.eq_1
public  PCQ constant_centering_addRemove_at_most_2x
public  PCQ constant_centering_replace_zero_gain
public  PCQ continuousOn_gaussianTradeoff
public  PCQ cosinePriorDensity
public  PCQ cosinePriorDensity.eq_1
public  PCQ cosinePriorDensity_endpoints
public  PCQ cosinePriorDensity_integral_eq_one
public  PCQ cosinePriorDensity_nonneg
public  PCQ cosinePriorMeasure
public  PCQ cosinePriorMeasure.eq_1
public  PCQ cosinePriorMeasure_ae_Ioo
public  PCQ cosinePriorMeasure_ibp
public  PCQ cosinePriorMeasure_integral_eq
public  PCQ cosinePriorScore
public  PCQ cosinePriorScore.eq_1
public  PCQ cosinePrior_fisherInfo_eq
public  PCQ cosinePrior_fisherInfo_from_score
public  PCQ cosinePrior_ibp
public  PCQ cosinePrior_score_eq_neg_deriv_div
public  PCQ cov_U0_eq_Vtot_sub_SigmaPerp
public  PCQ crossMat
public  PCQ crossMat.eq_1
public  PCQ disk_in_square_gaussian
public  PCQ dotProd
public  PCQ dotProd.eq_1
public  PCQ dotProd_comm
public  PCQ dotProd_self
public  PCQ dotProd_sq_le
public  PCQ ensembleMean
public  PCQ ensembleMean.eq_1
public  PCQ ensemble_limit_pivot_law_eq
public  PCQ erratum_ipmLin_does_not_imply_wasserstein1
public  PCQ erratum_lemma1_square_before_pospart_false
public  PCQ example1_d100_joint_separation
public  PCQ example1_d100_joint_separation_aux
public  PCQ example1_d100_num_bound
public  PCQ example1_d100_separation
public  PCQ exp_div_one_add_exp_mem_Ioo
public  PCQ expectedW1SqRisk
public  PCQ fairSignLaw
public  PCQ fairSign_Z_plus_U_exact_moments
public  PCQ filter_budget_telescoping
public  PCQ firewallFlatQuery
public  PCQ firewallFlatQuery.congr_simp
public  PCQ firewallMeasureKernel
public  PCQ fixedSizeEnsembleKernel
public  0   flatCoord
public  0   flatCoord._proof_1
public  0   flatCoord.congr_simp
public  0   flatCoord.eq_1
public  PCQ flatRound
public  PCQ flatRound._proof_1
public  PCQ flatRound._proof_2
public  PCQ flatRound.congr_simp
public  PCQ flatRound.eq_1
public  PCQ flow_matching_pythagorean
public  PCQ flow_matching_pythagorean_condExp
public  PCQ fullRoundHist
public  0   fullRoundHist._proof_1
public  PCQ gaussianPDFReal_one_le_dom
public  PCQ gaussianReal_Iic_eq_stdNormalCDF
public  PCQ gaussianReal_abs_le
public  PCQ gaussianReal_ac_and_rnDeriv_one
public  PCQ gaussianReal_anderson_strict
public  PCQ gaussianReal_exp_sq_div_four
public  PCQ gaussianReal_laplace_sq
public  PCQ gaussianReal_map_affine
public  PCQ gaussianSampleMeasure_eq_withDensity
public  PCQ gaussianSample_hasDerivAt_and_continuous_deriv
public  PCQ gaussianSample_score_integrable
public  PCQ gaussianTradeoff
public  PCQ gaussianTradeoff_antitone_mu
public  PCQ gaussianTradeoff_eq_cdf
public  PCQ gaussianTradeoff_le_epsDeltaSymTradeoff_iff
public  PCQ gaussianTradeoff_one_arg
public  PCQ gaussianTradeoff_one_sub_cdf
public  PCQ gaussianTradeoff_symm
public  PCQ gaussianTradeoff_zero_arg
public  PCQ gaussianVecMeasure
public  PCQ gaussianVecMeasure_ac_and_rnDeriv
public  PCQ gaussianVecMeasure_eq_withDensity
public  PCQ gaussianVecMeasure_map_add
public  PCQ gaussianVecMeasure_map_dotProd
public  PCQ gaussianVecMeasure_one_coord_integrable
public  PCQ gaussianVecMeasure_one_l2Norm_integrable
public  PCQ gaussianVecMeasure_one_meanVec
public  PCQ gaussianVecMeasure_one_translate
public  PCQ gaussianVecMeasure_zero_l2Norm_le
public  PCQ gaussianVecMech_probFDP
public  PCQ gaussianVec_clip_tail_bound
public  PCQ gaussianVec_exp_normSq_div_four
public  PCQ gaussianVec_score_moments
public  PCQ gaussian_max_exp_bound
public  PCQ gaussian_max_exp_bound._proof_2
public  PCQ gramMat
public  PCQ gramMat.eq_1
public  PCQ gronwall_ode_W1_coupling_bound
public  PCQ gronwall_ode_transport_bound
public  PCQ h3_automatic_of_bounded_cond
public  PCQ hasDerivAt_gaussianPDFReal_mean
public  PCQ hasDerivAt_stdNormalCDF
public  PCQ hockeyStick_properties
public  PCQ hotellingF
public  PCQ hotellingFLaw
public  PCQ hotellingF_affine_invariance
public  PCQ hotellingT2
public  PCQ iidStdNormal
public  PCQ instIsProbabilityMeasureCanonicalP
public  PCQ instIsProbabilityMeasureFairSignLaw
public  PCQ instIsProbabilityMeasureGaussianVecMeasure
public  PCQ instIsProbabilityMeasureIidStdNormal
public  PCQ instIsProbabilityMeasureJointLimitLaw
public  PCQ instIsProbabilityMeasureNonCentralT
public  PCQ instIsProbabilityMeasureRademacher
public  PCQ instIsProbabilityMeasureSampleVarLaw
public  PCQ instIsProbabilityMeasureStudentT
public  PCQ instIsProbabilityMeasureUniformFintype
public  PCQ integrable_eval_pi
public  PCQ integrable_id_gaussianReal_one
public  PCQ integrable_mul_eval_pi
public  PCQ integral_dotProd_eq
public  PCQ integral_gaussianSampleMeasure_eq_volume
public  PCQ integral_gaussianVecMeasure_eq_volume
public  PCQ integral_pow_four_stdNormal
public  PCQ integral_sq_stdNormal
public  PCQ integral_sqrt_le_sqrt_integral
public  PCQ integral_stdNormalPDF
public  PCQ ipmLin
public  PCQ ipmLin_eq_l2Norm_mean_diff
public  PCQ ipmLin_le_wasserstein1
public  PCQ isProb_map
public  PCQ isProbabilityMeasure_adaptiveGaussKernel
public  PCQ isProbabilityMeasure_adaptiveGaussKernel._f
public  PCQ isProbabilityMeasure_bernoulliBoolMeasure
public  PCQ isProbabilityMeasure_bernoulliSplitList
public  PCQ isProbabilityMeasure_bernoulliSplitList._f
public  PCQ isProbabilityMeasure_bernoulliSplitMultiset
public  PCQ isProbabilityMeasure_canonicalQ
public  PCQ isProbabilityMeasure_cosinePriorMeasure
public  PCQ isProbabilityMeasure_kurt3Measure
public  PCQ isProbabilityMeasure_radMeasure
public  PCQ isProbabilityMeasure_staticReweightMeasure
public  PCQ isValidTradeoff_gaussianTradeoff
public  PCQ isValidTradeoff_tensorTradeoff
public  PCQ jointLimitLaw
public  PCQ jointLimitLaw.eq_1
public  PCQ klDiv_gaussianReal_one
public  PCQ klDiv_gaussianVec_one
public  PCQ kurt3Measure
public  P   kurt3Measure._proof_1
public  P   kurt3Measure._proof_2
public  PCQ l2Norm
public  PCQ l2Norm.eq_1
public  PCQ l2NormSq
public  PCQ l2NormSq.eq_1
public  PCQ l2NormSq_eq_zero_iff
public  PCQ l2NormSq_neg
public  PCQ l2NormSq_nonneg
public  PCQ l2NormSq_smul
public  PCQ l2NormSq_zero
public  PCQ l2Norm_add_le
public  PCQ l2Norm_clipL2_le
public  PCQ l2Norm_clippedRecordContrib_le
public  PCQ l2Norm_eq_zero_iff
public  PCQ l2Norm_nonneg
public  PCQ l2Norm_smul
public  PCQ l2Norm_sq
public  PCQ l2Norm_sub_eq_norm_neg
public  PCQ l2Norm_sub_le
public  PCQ l2Norm_zero
public  PCQ lemma1_fvt_chiSq_contraction
public  PCQ lemma1_ghost_sq_of_fisher_bound
public  PCQ lemma1_ghost_zero_of_score_mean_zero
public  PCQ lemma1_weight_optimization
public  PCQ lintegral_fin_prod_pi
public  PCQ lintegral_pi_prod
public  PCQ lintegral_posPart_sub_eq_half_sq
public  PCQ lintegral_rnDeriv_sq_eq_hockeyStick
public  PCQ lsObjective
public  PCQ lsObjectiveQ
public  PCQ lsObjectiveQ_eq_trace_expand
public  PCQ lt_canonicalInv_iff
public  PCQ mEstimator_studentized_linearization
public  PCQ matApply
public  PCQ matApply.eq_1
public  PCQ matVec
public  PCQ meanVec
public  PCQ meanVec.eq_1
public  PCQ measurable_adaptiveGaussStep
public  PCQ measurable_canonicalInv
public  PCQ measurable_cosinePriorDensity
public  PCQ measurable_cosinePriorScore
public  PCQ measurable_integral_of_bounded
public  PCQ measurable_map_prodMk
public  PCQ measurable_prefixHist
public  PCQ mech3LimitPivot
public  PCQ minimaxW1Risk
public  PCQ negative_addRemove_variable_size_fails_probFDP
public  PCQ negative_bernoulliSplit_shardSize_leaks_probFDP
public  PCQ negative_constant_centering_zero_replace_gain
public  PCQ negative_deterministic_not_probFDP_gaussian
public  PCQ negative_naive_single_table_ci_undercoverage
public  PCQ negative_single_table_ci_undercoverage
public  PCQ negative_single_table_ci_undercoverage._proof_1
public  PCQ negative_zero_measure_not_probFDP
public  PCQ negative_zero_measure_not_probPureDP
public  PCQ nnL2NormSq
public  PCQ nnSq
public  PCQ nnSq._proof_1
public  PCQ nnSq_ne_zero
public  PCQ nonCentralTMeasure
public  PCQ nonCentralTMeasure_zero
public  PCQ orthogonal_score_decomposition_and_cov_splitting
public  PCQ p17_integrable_eval_pi
public  PCQ p17_rawBar_sq_int
public  PCQ pathwise_sensitivity_addRemove
public  PCQ pathwise_sensitivity_replace
public  Q   permSplitInf
public  Q   permSplitSel
public  PCQ pivotScale
public  PCQ pivotScale.eq_1
public  PCQ pivotScale_gt_one
public  PCQ pivotScale_lt_one
public  PCQ pivotScale_one
public  PCQ pivotScale_pos
public  PCQ poissonSubsampleMix
public  PCQ poisson_subsample_both_orientations
public  PCQ poisson_subsample_tradeoff_ge
public  PCQ prefixHist
public  0   prefixHist._proof_1
public  PCQ prefixHist.eq_1
public  PCQ prefixHist_finSnoc_castSucc
public  PCQ prefixHist_finSnoc_last
public  PCQ privateMeanMech
public  PCQ privateMeanMech_joint_expected_l2_error
public  PCQ privateMeanMech_probFDP
public  PCQ prop1_part1_consistency
public  PCQ prop1_part1_consistency_in_prob
public  PCQ prop1_part1_schur_minimizer
public  PCQ prop1_part1_singular_gram_counterexample
public  PCQ prop1_part1_singular_gram_seq_counterexample
public  PCQ prop1_part2_collapsed_Z_plus_U
public  PCQ prop1_part2_collapsed_Z_plus_U_model
public  PCQ prop1_part2_heteroskedastic_OLS
public  PCQ prop1_part2_heteroskedastic_OLS_model
public  PCQ pureDPToGDP
public  P   pureDPToGDP._proof_1
public  PCQ pureDPToGDP_le
public  PCQ pureDPToGDP_nonneg
public  PCQ quadForm
public  PCQ quadForm_sBet_eq_sampleVar
public  PCQ radMeasure
public  PCQ rademacherMeasure
public  PCQ remark2_contrast_only_bias_insufficient
public  PCQ remark3_slow_derivative_drift
public  PCQ remark4_d100_numerical_floor
public  PCQ remark4_discrete_W1_ball_lower_bound
public  PCQ remark4_gaussian_centered_ball_le
public  PCQ remark4_gaussian_chiSq_chernoff
public  PCQ rhoUnrep
public  PCQ rhoUnrep_eq_schur
public  PCQ roundHist
public  PCQ roundHist._proof_1
public  PCQ roundHist._proof_2
public  PCQ roundHist.congr_simp
public  PCQ roundHist_prefixHist
public  PCQ sBet
public  PCQ sBet.eq_1
public  PCQ sBet_shift_invariant
public  PCQ sampleMean
public  PCQ sampleMean.eq_1
public  PCQ sampleVar
public  PCQ sampleVarLaw
public  PCQ sampleVarLaw_pos_ae
public  PCQ sampleVar_nonneg
public  PCQ sampleVar_pos_ae
public  PCQ scoreMat
public  PCQ scoreMat.eq_1
public  PCQ sq_integral_le_integral_sq
public  PCQ staticReweightMeasure
public  PCQ staticReweightMeasure._proof_1
public  PCQ staticReweightMeasure_coord_integrable
public  PCQ stdNormalCDF
public  PCQ stdNormalCDF_continuous
public  PCQ stdNormalCDF_eq_setIntegral
public  PCQ stdNormalCDF_le_one
public  PCQ stdNormalCDF_lt_one
public  PCQ stdNormalCDF_neg
public  PCQ stdNormalCDF_nonneg
public  PCQ stdNormalCDF_pos
public  PCQ stdNormalCDF_stdNormalQuantile
public  PCQ stdNormalCDF_strictMono
public  PCQ stdNormalCDF_sub_eq_intervalIntegral
public  PCQ stdNormalCDF_surjOn_Ioo
public  PCQ stdNormalCDF_tendsto_atBot
public  PCQ stdNormalCDF_tendsto_atTop
public  PCQ stdNormalCDF_zero
public  PCQ stdNormalPDF
public  PCQ stdNormalPDF.eq_1
public  PCQ stdNormalPDF_continuous
public  PCQ stdNormalPDF_eq
public  PCQ stdNormalPDF_integrable
public  PCQ stdNormalPDF_neg
public  PCQ stdNormalPDF_pos
public  PCQ stdNormalQuantile
public  PCQ stdNormalQuantile_half
public  PCQ stdNormalQuantile_stdNormalCDF
public  PCQ stdNormalQuantile_strictMonoOn
public  PCQ stdNormalQuantile_symm
public  PCQ studentPivot
public  PCQ studentPivot_abs_le_iff_of_pos
public  PCQ studentPivot_gaussian_limit_eq
public  PCQ studentPivot_smul_pos
public  PCQ studentTMeasure
public  PCQ studentT_coverage_strictAnti_scale
public  PCQ studentized_taylor_remainder_bound
public  PCQ sum_fin_mul_eq_double_sum
public  PCQ tendstoInProb_comp_continuousAt
public  PCQ tendstoInProb_prodMk
public  PCQ tendstoInProb_table_of_entries
public  PCQ tensorList
public  PCQ tensorList._f
public  PC  tensorList._sparseCasesOn_1
public  PCQ tensorList._sunfold
public  PCQ tensorList.match_1
public  PCQ tensorTradeoff
public  PCQ theorem1_part1_adaptiveGaussFilter_probFDP
public  PCQ theorem1_part1_firewall_addRemove_probFDP
public  PCQ theorem1_part1_firewall_replace_probFDP
public  PCQ theorem1_part1_interleaved_blackwell_probFDP
public  PCQ theorem1_part3_bernoulliSplit_addRemove_probFDP
public  PCQ theorem1_part3_fixedPubSizeEnsemble_probFDP
public  PCQ theorem1_part3_fixedSplit_joint_replace_probFDP
public  PCQ theorem1_part3_randomPermSplit_replace_probFDP
public  PCQ theorem1_part3_sampleSplit_addRemove_probFDP
public  PCQ theorem1_part3_sampleSplit_replace_probFDP
public  PCQ theorem1_part3_zeroEpsEnsemble_probFDP
public  PCQ theorem2_part_a_exact_calibration_iff
public  PCQ theorem2_part_a_hotelling_F_reduction
public  PCQ theorem2_part_b_Z_plus_U_model
public  PCQ theorem2_part_b_mechanism1_overcoverage
public  PCQ theorem2_part_c_fixed_bias_collapse
public  PCQ theorem2_part_c_fixed_bias_pivot_collapse_div
public  PCQ theorem2_part_c_local_bias_undercoverage
public  PCQ theorem2_part_d_mech3_conditioning_blowup
public  PCQ theorem2_part_d_mech3_exact_root
public  PCQ theorem2_part_d_mech3_limit_ne_studentT
public  PCQ theorem2_part_e_heteroskedastic_OLS
public  PCQ theorem2_part_e_mechanism4_undercoverage
public  PCQ theorem3_part1_clamped_fvt
public  PCQ theorem3_part1_clamped_vanTrees
public  PCQ theorem3_part1_minimax_W1_end_to_end
public  PCQ theorem3_part1_minimax_W1_lower_bound
public  PCQ theorem3_part2_randomized_static_reweighting_barrier
public  PCQ theorem3_part2_static_reweighting_barrier
public  PCQ theorem3_part3_joint_private_transport_ipm_upper
public  PCQ theorem3_part3_localized_chiSq_prob_bound
public  PCQ theorem3_part3_particles_ipm_upper
public  PCQ tradeoffFn_bind_ge_of_pointwise
public  PCQ tradeoffFn_canonicalPair_eq
public  PCQ tradeoffFn_compProd_ge_tensor
public  PCQ tradeoffFn_eq_of_gaussian_llr
public  PCQ tradeoffFn_gaussianReal_eq
public  PCQ tradeoffFn_gaussianVecMeasure_eq
public  PCQ tradeoffSet_bddBelow'
public  PCQ tradeoffSet_nonempty'
public  PCQ transportedCloud
public  PCQ uniformFintypeMeasure
public  PCQ uniformFintypeMeasure.congr_simp
public  PCQ wasserstein1
public  PCQ wasserstein1_gaussianVec_one
public  PCQ wasserstein1_wellDefined_of_hasFiniteFirstMoment
public  PCQ wasserstein2
public  PCQ wasserstein2_gaussianVec_one
public  PCQ witness_lemma1_fvt_chiSq_contraction
public  PCQ witness_lemma1_informative_contraction
public  PCQ witness_prop1_schur_and_consistency
public  PCQ witness_theorem1_part1_adaptiveGaussFilter
public  PCQ witness_theorem1_part1_adaptiveGaussFilter._proof_2
public  PCQ witness_theorem1_part1_bandMF
public  PCQ witness_theorem1_part2_nonconstant_pureDP
public  PCQ witness_theorem1_part2_pureDPToGDP
public  PCQ witness_theorem1_part3_randomized_splits
public  PCQ witness_theorem1_part3_randomized_splits._proof_1
public  PCQ witness_theorem1_part3_sampleSplit_and_zeroEpsEnsemble
public  PCQ witness_theorem2_parts_a_b_c_d_e
public  PCQ witness_theorem3_part1_minimax_W1
public  PCQ witness_theorem3_part1_minimax_W1_end_to_end
public  PCQ witness_theorem3_parts_2_3_and_example1

```

</details>
