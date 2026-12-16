# Paper 11 · Round 1 hostile Lean 4 audit

**MAJOR REVISION — 3 P0, 7 P1, 2 P2.**

The adaptive SPIDER transcript privacy proof and finite-space information bound are substantial. The principal population stationarity and minimax guarantees remain unproved for the paper's algorithms. The most serious application defect is that the two Proposition 3 lemmas cannot describe the same gradient in the intended nontrivial setting. Restrict the scope claims immediately, then connect the output laws to the risks.

Reviewed [Paper11_NonConvexSCO.lean](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper11_NonConvexSCO.lean) against [prob13_book.tex](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob13_book.tex). The numbered items below group related defects by the result or check they affect.

## Findings

Severity applies to the advertised formalization. A P0 for a misleading headline or an impossible application does not mean Lean accepted a proof of False. Each numbered item counts once. L refers to the target Lean file and T to the supplied TeX.

### P0-1 — The advertised full peeled theorem assumes the peeled conclusions

L42, 61–66, 3673–4131 against T511–517, 661–772. The header advertises full-budget peeled uniform convergence, an incorrect cancellation and a different dimension dependence. The actual identity is **η² c₂² d = (q−1)/(4q²)**, exactly as in T670–672. At q=1 it vanishes even for positive β, immediately contradicting the table's η c₂ √d = √(β/2). The true first rate term is **L√(d log(en)/n)**, compared with the table's order (√d/n)^(1/2). The missing d^(1/4) is polynomial.

* L3703 proves a scalar induction given the entire recurrence. L3740 bounds noise and the expression R₀ = 6ηTL. Its conclusion contains no iterate or expectation. The link E‖wₜ‖² ≤ R₀² and the random-output version are missing.
* L3832, 3858 use real entropy and already integrated Minkowski bounds. There is no net indexed by points, random supremum Z_R, or law. L3945 and 3991 bound logs and finite sums. L4023 proves the normalized envelope estimate given an integral identity and a line-segment bound. There is no Markov shell probability, shellwise Cauchy–Schwarz argument, or countable shell recombination producing either required moment.
* L4053 `theorem2_peeled_full_budget` takes `hpop_tri`, `hgen`, `hY2`, and `hemp`. The latter three already give the final generalization, normalized second moment, and empirical estimates. The constants C_g,C_y are arbitrary nonnegative inputs. No uniform constants are constructed. At unit parameters with δ=1/4 one can set C_g=E_gen=E_pop=A for any A≥0 and C_y=E_Y2=E_emp=0. The output bounds A by itself plus positive terms. This is valid algebra with no statistical force by itself.

**Repair.** Prove the two peeled estimates for the actual output and endpoint, with constants independent of the problem parameters, and apply them to the empirical guarantee. Until then label the result as conditional rate arithmetic and correct the table.

### P0-2 — Theorem 3's advertised minimax characterization has no risk bounds for algorithms

L44, 66–70, 4160–5401 against T530–555, 779–1020. The disclosure about geometry omits much of the reduction. In particular the comments at L4843–4850, 5056–5060 and 5260–5263 go beyond the statements.

| Component | What the proof establishes and where it stops |
|---|---|
| Localization and upper bounds | L4160 assumes a point, comparison with zero, a gap at that point and stationarity for a supplied vector field. Choose w*=0 and gradF identically zero for **any** F. There is no derivative relation or minimizer existence theorem. L4466 gives the choices of r,R, the SCO cap and an inequality between formulas. L4571 compares logs for A,z≥1. Neither gives an expectation. |
| Exponential mechanisms | L4192–4216 genuinely proves pure DP on finite candidate indices. L4217–4369 proves normalization, positive finite partition and pure DP for a fixed positive finite base measure, including atomic measures. This generality is legitimate. L4370 proves a genuine conditional tail given a measurable positive good set, mass ratio and pointwise score bound. The ball law, good-ball construction, integration of the tail, averaging over samples, and pure-DP to zCDP to population generalization application in T824–866 remain unassembled. |
| Funnel and packing | L4588–4681 proves norm, sharp Lipschitz bound for the proposed vector field, value gap to the center and outside-radius separation. It does not derive the field as the derivative, certify the full loss class or build the hard family. L4694 proves 2a pₐ z ≤ log(A/(2pₐ)) with the paper's clipped pₐ. The formula in the header is different. |
| ERM | L4851 genuinely applies Hamming group packing to a probability-guarded algorithm for n≥16. Given sets, disjointness, size and distances, some success probability is ≤1/2, with rounding bounds. No center, loss, gap or gradient appears in the success event. Identical datasets and empty sets are allowed subject to the size condition. L5021 is a two-event inequality for Vec 1, even for the same dataset and empty events. The construction in arbitrary d and conversion to expected gradient risk are missing. |
| SCO | L5061 takes reals q with sum ≤1 and a cardinality inequality. Even q≡−1 works given that size. The theorem finds some qⱼ ≤ exp(−4εp₄n)/2. It contains no DP mechanism, mixture, product sample, coupling, binomial count or application of group privacy. T927–951 supplies precisely these steps. The contradiction needs strict > for all j as in the source, whereas the comment says ≥. |
| Statistical | L5139 separates two explicit scalar expressions. L5264 gives a real product Bernoulli KL bound ≤2/3 and Le Cam testing inequality for events **in the sample space** Fin n → Bool. Its comment writes output laws bound through M. There is no M in the type. Randomized tests, measurable gradient decision regions, and the conversion to Ω(L′/√n) expected loss remain open. |

**Repair.** State separate ERM and SCO theorems quantifying over admissible instances and output laws. For the lower bounds, construct a hard instance for each algorithm and carry the testing/packing inequality through to its expected norm. For the upper bounds, instantiate the distribution and integrate. Retain the component lemmas under narrower titles.

### P0-3 — Proposition 3's privacy and utility hypotheses cannot hold together in the intended nonzero complement

L1138–1159, 5663–5816 against T1065–1085. `prop3_one_step_denoising_collapse` proves genuine orthogonal cancellation and both pointwise inequalities. `prop3_one_step_denoising_probZCDP` really composes a ρ/2-private input with a Gaussian query of variance 4L²/(n²ρ) and maps to the final iterate. But its `IndividualSmoothLip` forces ‖empGrad(S,w)‖ ≤ L everywhere. The source deliberately bounds **differences between samples** because the common quadratic has unbounded gradient.

For a unit v in U-perp, projected smoothness forces G(tv)=G(0). Identifying the empirical gradient in the privacy result with G(w)+βP_perp w makes its change from 0 to tv have norm βt. Set t=3L/β. The global norm bound gives at most 2L, a contradiction. Each lemma separately has models. Their intended common application with β,L>0 and nontrivial U-perp has none. Taking U-perp zero erases the phenomenon. There is also no integrated noise/utility conclusion.

**Repair.** Require measurable queries and a uniform adjacent sensitivity bound 2L/n. Derive it by cancellation of the shared quadratic, then integrate the pointwise bound under that same final-step law.

### P1-1 — General-space Fact 1 and gradient generalization lack the learning-model instantiation

L36–39, 51–60, 1138–1293, 1361–2416 against T164–320, 597–612. The strong finite result deserves credit. `fact1_zcdp_mutual_info_fin` builds the product weights, marginal and MI sum from PMFs, proves the prefix decomposition and log-sum/convexity estimates, and handles zero support via adjacent absolute continuity. Positive joint mass implies positive marginal, so totalized division/log does not erase a positive-mass term. A Gaussian transcript lies outside this finite-output theorem.

* L1361 bounds an arbitrary real I_WS assuming its bound by a sum of neighboring KL suprema. Under zCDP these KLs are finite and the sets inhabited. There is no sample law or mutual-information definition in the type. The assumed inequality already packages most of T196–211.
* The individual model has bounded, Lipschitz g and a descent inequality for all ordered pairs. Swapping the pair and using Lipschitz g controls the opposite Taylor remainder, so treating g as wholly arbitrary **here** would be unfair. The sample law, measurability in z and population gradient identification are absent. L1999 proves a variance estimate given integrability, common means and centered orthogonality. L2121 proves bounded differences. L2138 applies Donsker–Varadhan to arbitrary h under two probability measures given KL, integrability and MGF bounds. It never constructs the joint law or obtains that MGF for the gradient gap.
* L2220–2297 gives the correct signed normalized difference, zero at coincidence and genuine pointwise telescoping with endpoint gap. L2298 bounds the individual slope by L. L2310 applies DV given the square-exponential moment ≤2 and KL for arbitrary Y. L2347 evaluates the Gaussian factor numerically. L2366 optimizes an assumed family of scalar inequalities over θ. No theorem identifies this Y with the endpoint random variable or proves the concentration premise.
* The actual bounds agree with T245–249 and T597–612. They are L/√n + √2 L√ρ′, (8/3)L²(ρ′+log 2/n), and 2L²ρ′ + L²(1+2 log(2+2nρ′))/n. The table gives different constants and misses the sharpened logarithm.

**Repair.** Introduce the joint and product marginal laws, prove the identifications and specialize the transfer bounds. Delineate remaining concentration assumptions in those terms.

### P1-2 — Theorem 1 has transcript privacy and a rate calculation, with no theorem connecting the two

L40, 61–66, 2422–3591 against T328–493. The header does disclose expectation-level omissions. The missing argument extends well beyond cross-term cancellation.

* **Privacy passes.** L2531 reconstructs the iterate from previous releases. L2546–2572 use the last velocity plus the empirical gradient difference and movement-scaled noise on inner steps. L2667–2692 builds Markov kernels and the actual Kq-round `adaptivePi`. L2699–2915 charges ρ′/(2K) at starts and ρ′/(2K(q−1)) inside. A zero move makes the inner release data independent, and q=1 has only starts. Both guarded privacy results apply to the calibrated transcript. L2921 gives the polynomial count with the active-regime conditions and budget inequality.
* **Missing output.** There is no single early-exit/active mechanism with a fresh uniform index over pre-update iterates as in T356–358. The throttle definition L2510 is never applied in such a mechanism. Privacy of that output is a reasonable postprocessing consequence, but the transcript, endpoint and randomly selected iterate are different laws.
* **Empirical utility.** L3023 and 3037 prove an identity and coefficient sign. L3081 sums the assumed within-epoch variance estimates `herr`. L3168 takes the whole summed expected descent inequality `hdescent`, including its step-sum coefficient. It drops a nonpositive term and proves a squared bound and its square-root relaxation. No expectation under the transcript, tower identity, finite-moment proof, telescoped descent or uniform-index identity is supplied to this theorem.
* **Population utility.** L3313 takes the triangle bound and either all three active estimates or the exit condition with E_pop ≤ L. L3394 assumes the resulting tradeoff at the chosen throttle. L3486 assumes the expanded ρ bound and changes variables. L3571 genuinely proves floor dominance under the stated inequality. The final constants match T486–488 and T614–621. An arbitrary negative E_pop even satisfies the rate premise, impossible for an expected norm.

**Repair.** Define the output law, including the public exit and uniform index, and prove a result for the integral of the gradient norm under it. If conditional, state assumptions at the level of random variables and identify exactly which inequalities are inputs.

### P1-3 — Corollary headlines overstate or misstate the exponent comparisons

L43, 45, 4124–4146, 5394–5480 against T519–522 and 557–569. Corollary 1 correctly proves real exponent implications. For a≥1/3 the high-privacy threshold is b>(2−a)/10. The table's b>a/3 fails already at a=1/3, b=1/8. Then b>1/9 but the throttle floor exponent −1/3 is **larger** than −17/48 for the comparator privacy term. Also (a−1)/2 beats (a−2)/5 only below a=1/3, with equality at the boundary. There is no three-way public selector, privacy proof for it or treatment of varying log factors.

Corollary 2 compares d/(εn), (√d/(εn))^(2/3), (√d/(εn))^(1/2), and √(d/n) under the correct strict finite-parameter tests. The table describes a different conjecture. The SCO comparisons require the dimension condition as well to control the privacy term. Finite strict inequalities alone do not prove asymptotic separation with logarithms or supply an algorithm contradicting a uniform lower bound. **Repair** by correcting the table and explicitly labeling the exponent tests, or proving selection and the limiting statements with a specified log regime.

### P1-4 — Proposition 1 proves only the supplied-point version of the weaker alternative

L5486–5550 against T1026–1044. The source asserts existence at radius Δ/α. Lean takes a point, a value comparison and first-order equality for an independent vector field, and proves radius **2Δ/α**, the fallback in the final parenthesis. The disjoint-support count ≥M−1 and constant Dirac pure privacy are substantive. M=1 gives a legitimately trivial count. **Repair** by establishing existence with the sharp radius, or labeling the weaker conditional variant and linking the fields to the objectives.

### P1-5 — Proposition 4 has no objective-perturbation counterexample as a probability law

L71–77, 5818–6138 against T1128–1204. L5836 bounds the proposed derivative functions without proving they differentiate the losses. L5917 gives a meaningful necessary trough condition for a global minimizer given the period representation and interior constraint. L6068 proves only strict uniqueness for |b|<L/2, despite the suffix `and_dp_failure`. L6118 is a correct generic support-separation implication. It assumes zero mass and the decisive strict probability gap. Positive mass is additionally needed for pure failure.

Missing are the adjacent empirical objectives, measurable output (including the no-minimizer case), measurable distinguishing set, and both probability estimates for this mechanism. T1190–1204 bounds a period sum symbolically to obtain Pr(|b|≤L/4)−τ. The header describes a numerical integral giving ≥1/16, which cannot hold uniformly as σ/L tends to infinity for the stated interior event under S. Line T1136 also reverses the δ direction in the prose. An event with mass p against zero forces δ≥p for privacy, hence failure for **δ<p**. Lean's strict direction is sound. **Repair** by constructing the mechanism and event and proving the symbolic estimate before applying the generic criterion.

### P1-6 — The gate trusts suffixes that a user can supply

L6408–6436. In a separate scratch module I placed `unsafe def Test.ctorIdx._impl : Nat := 7` before an exact copy of the gate. The gate printed PASSED for one declaration. The independent enumeration printed `unsafe=true` on that same name. The gate's test does not establish compiler provenance. Similar name tests govern partial and implemented-by exceptions. This is a demonstrated false negative in the gate, with no evidence of use in the target. **Repair** by rejecting all flags for this module if possible, otherwise validate exceptions against the actual parent inductive and generated declaration metadata.

### P1-7 — The compiled witnesses do not exercise the advertised applications

L6144–6347. The following statements compile as small tests. They provide no shared instance discharging the missing utility assumptions.

* L6156 uses zero loss and n=4, d=1, ρ′=0.01, K=1, q=2, η=1 for privacy. This gives u=2.5, where Algorithm 1 would exit. The count uses **n=100** separately. L6203 checks a cancellation, a finite sum and one exponent at a=1/4 (comment says 1/2).
* L6222 uses identical zero candidates and zero gradient. It proves a packing inequality and one rate comparison. The advertised Le Cam invocation is absent. L6245 uses zero fields and a zero map, extracts constant privacy, and tests two deterministic Proposition 4 facts. It never instantiates Proposition 3.
* L6273 is a real adjacent unnoised-gradient failure for all three DP notions. L6320 is one scalar comparison at 100. L6330 separates two Boolean-indexed Dirac outputs, with no Gaussian perturbation or minimization. These controls have different reach.

**Repair.** Use a nonconstant loss on an active run with one parameter set. Test a genuine good-ball law, hard family and randomized test. Check each promised theorem is actually instantiated and keep generic controls labeled as such.

### P2-1 — Appendix A.2/A.3 descriptions use the wrong expressions

L41, 3592–3665 against T491–493, 623–659. The unfloored and floored u expressions are n^(−1/10) and n^(−1/4) at d=n, m=1/n. With x=n^(−1/2) the former is x^(1/5), not x^(3/8). There is no Huber trajectory or limiting factor 2. The two geometric-mean identities correspond to √d/(εn)^(3/4) and d^(1/8)/n^(3/8), with no minimization over D. Correct these summaries.

### P2-2 — Proposition 2 is the pointwise linear-map core

L5552–5659 against T1046–1064. The corner induction proves the sharp ‖Aμ‖≤Lγ for arbitrary bounded corners and coordinatewise bias, including γ=0. It is a useful exact reduction. The interpretation A=JΦ(w)ᵀ and μ=E z and the differentiation of population risk remain informal. State that boundary explicitly.

## Checks with no additional finding

**Section 1, L102–1128 and T171–188.** I checked the imported definitions in DPTheory/Defs.lean L78, 242–249, 1121 and DPTheory/Composition.lean L700–710. Adjacency means at most one substitution. The guarded predicates require probability measures and nonnegative budgets. The adaptive construction starts at the empty Dirac history and extends by compProd and Fin.snoc. L607–666 uses the conditional Radon–Nikodym moment calculation, L825–869 uses measurable postprocessing and induction under countable generation, Markov kernels and conditional privacy for every fixed history. The k=0 case is the correct base. L331 uses calibrated monotonicity and conversion in the source range 0<ε≤1 and 0<δ<1/2. L870–1054 establishes the KL bound. L1057 requires probability laws, finite KL and integrability of f and exp(f) under the respective measures. The DV inequality is proved. I found no zero-output-measure bypass, spurious infinite-KL toReal conversion, or claim that the generic composition assumptions are automatically satisfied by arbitrary kernels.

## Verification record

- Lean 4.37.0. Required command run from the project root with the Elan path prepended. **Exit 0, 0 errors, 0 warnings**. The 48 output lines were 45 axiom reports including wrapped lines and the gate success message. No leanchecker run.
- Target SHA-256 before `4cf43ee8bfc6d97fbaee1ab4c888bac30b77b65ac6c99db63a013990837c5fd3`
- Target SHA-256 after  `4cf43ee8bfc6d97fbaee1ab4c888bac30b77b65ac6c99db63a013990837c5fd3`
- Only the review was written in the project. All test modules and build outputs for the audit were under /tmp/a11astra. No source, configuration or existing Lean edits.

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper11_NonConvexSCO.lean
```

**Independent inventory.** I verified the entire target was a byte-identical prefix of the scratch module, with a second checker appended at EOF. The scratch module name changes private-name prefixes. The checker enumerated the complete local constants map, including private and generated names without namespace filters or suffix exceptions. There were **322 distinct rows** matching the target gate count, including DPTheory.HammingAdj.congr_simp outside the paper namespace. By kind there were 281 theorem entries, 38 definitions, one inductive, one constructor and one recursor. These are environment entries, not a count of paper results.

| Transitive axiom set | Count |
|---|---:|
| Empty | 1 |
| propext | 101 |
| propext, Quot.sound | 6 |
| propext, Classical.choice, Quot.sound | 214 |
| Any other | 0 |

All 322 rows had unsafe=false, partial=false, implemented-by absent and extern=false. No opaque or axiom entries. The source inspection found no sorry, admit, native_decide or hidden implementation directives. The gate's last log line is the last line of the target (6436), with no subsequent declaration. This sweep uses Lean's own dependency collector independently of the gate and does not constitute a kernel replay. The successful unsafe-name tamper test used a separate module with `import Lean`, the single unsafe definition in P1-6, L6408–6436 verbatim and then the checker below.

**Adversarial results.** The final probe module importing the scratch build exited 0 with no diagnostics. It proves that the zero measure fails guarded zCDP, establishes the Proposition 3 incompatibility, and instantiates localization with arbitrary F, the false header threshold counterexample, the arbitrary-A peeled bound, the empty-event small-sample bound, and the negative E_pop throttle bound. As a positive control it also proves transcript zCDP with a genuinely data-dependent gradient, using the linear loss with gradient v on true and zero on false for any unit v. This tests the privacy lemma only. The probes expose weak interfaces and an impossible conjunction, without deriving a contradiction from the accepted Lean declarations alone.

<details>
<summary>Reproduction code for the complete inventory and eight probes</summary>

Save the first block as `/tmp/a11astra/sweep` and the second as `/tmp/a11astra/Probes.lean`. From the project root with the same PATH, run the shell block below. The per-name output is in the scratch log.

```lean

open Lean Elab Command in
run_cmd do
  let e ← getEnv
  let mut count := 0
  for (n,v) in e.constants.map₂.toList do
    count := count + 1
    let a ← liftCoreM (Lean.collectAxioms n)
    let impl := Lean.Compiler.getImplementedBy? e n
    let kind := match v with
    | .axiomInfo _ => "AXIOM"
    | .opaqueInfo _ => "OPAQUE"
    | .thmInfo _ => "theorem"
    | .defnInfo _ => "def"
    | .inductInfo _ => "ind"
    | .ctorInfo _ => "ctor"
    | .recInfo _ => "rec"
    | .quotInfo _ => "quot"
    let bad := a.any fun x => !#[`propext,`Classical.choice,`Quot.sound].contains x
    let flag := bad || v.isUnsafe || v.isPartial || impl.isSome || Lean.isExtern e n || kind == "AXIOM" || kind == "OPAQUE"
    IO.println s!"ROW {n} {kind} {a} flag={flag} badAx={bad} unsafe={v.isUnsafe} partial={v.isPartial} impl={impl} extern={Lean.isExtern e n}"
  IO.println s!"TOTAL {count}"
```

```lean
import Audit
open DPTheory DPTheory.Paper11 MeasureTheory

theorem no_zero (ρ : ℝ) : ¬ ProbZCDP (fun _ : Bool => (0 : Measure ℝ)) (fun _ _ => True) ρ := by
  intro h
  have hh := (h.1 true).measure_univ
  simp at hh

theorem no_join {d n : ℕ} {Z : Type} {f : Vec d → Z → ℝ} {g : Vec d → Z → Vec d}
    {L β βU : ℝ} (hL : 0 < L) (hb : 0 < β) (hn : 0 < n)
    (sl : IndividualSmoothLip f g L β) (S : Fin n → Z)
    (U P : Vec d →ₗ[ℝ] Vec d) (v : Vec d) (hv : ‖v‖ = 1) (hu : U v = 0) (hp : P v = v)
    (G : Vec d → Vec d) (smooth : ∀ w w', ‖G w' - G w‖ ≤ βU * ‖U (w' - w)‖)
    (join : ∀ w, empGrad g S w = G w + β • P w) : False := by
  let t := 3 * L / β
  have ht : 0 < t := by unfold t; positivity
  have same : G (t • v) = G 0 := by
    have hh := smooth 0 (t • v)
    simp [hu] at hh
    exact sub_eq_zero.mp hh
  have bound := (norm_sub_le (empGrad g S (t • v)) (empGrad g S 0)).trans
    (add_le_add (empGrad_norm_le hL.le hn sl S _) (empGrad_norm_le hL.le hn sl S _))
  rw [join, join, same, map_zero, smul_zero, add_zero, add_sub_cancel_left,
      map_smul, hp, norm_smul, norm_smul, hv, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg hb.le, mul_one] at bound
  have he : β * t = 3 * L := by unfold t; field_simp
  linarith

example (F : Vec 1 → ℝ) : ‖(0 : Vec 1)‖ ≤ (1 : ℝ) ∧ ‖(0 : Vec 1)‖ ≤ (2 : ℝ) * 1 / 1 :=
  theorem3_quadratic_localization F (fun _ => 0) (Δ := 1) (R := 1)
    (by norm_num) (by norm_num) 0 (by simp) (by simp) (by simp)

example : (1 / 3 : ℝ) / 3 < 1 / 8 ∧
    ((1 / 3 : ℝ) - 2) / 5 > (1 / 2) * ((1 / 3 : ℝ) / 2 + 1 / 8 - 1) := by norm_num

example (A : ℝ) (ha : 0 ≤ A) : A ≤ A + 4 * (4 : ℝ) ^ (2 / 3 : ℝ) *
    (Real.sqrt (Real.log (1 / (1 / 4 : ℝ)))) ^ (2 / 3 : ℝ) +
    8 * Real.sqrt 3 * Real.sqrt (Real.log (1 / (1 / 4 : ℝ))) := by
  have h := theorem2_peeled_full_budget (d := 1) (n := 1) (L := 1) (β := 1) (Δ := 1)
    (ε := 1) (δ := 1 / 4) (C_g := A) (C_y := 0) (E_emp := 0) (E_gen := A)
    (E_Y2 := 0) (E_pop := A) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha
    le_rfl le_rfl (by simp) (by simp) (by simp) (by
      dsimp only [spiderM, spiderX]
      positivity)
  simpa using h

example {n : ℕ} (M : (Fin n → Bool) → Measure (Vec 1)) (h : ProbPureDP M HammingAdj 1)
    (S : Fin n → Bool) :
    Real.exp (-1) ≤ (M S (∅ : Set (Vec 1))ᶜ).toReal + (M S (∅ : Set (Vec 1))ᶜ).toReal :=
  theorem3_part3_erm_small_n_lower_bound le_rfl h
    (by simp [HammingAdj, HammingDist]) MeasurableSet.empty MeasurableSet.empty (by simp)

example {d : ℕ} (v : Vec d) (hv : ‖v‖ = 1) :
    ∃ (f : Vec d → Bool → ℝ) (g : Vec d → Bool → Vec d) (sl : IndividualSmoothLip f g 1 1),
      g 0 true ≠ g 0 false ∧
      ProbZCDP (spiderTranscriptMech (by decide : 0 < 2) sl 1 2 1
        (Real.sqrt (spiderSigma1Sq 1 1 1 2)) (Real.sqrt (spiderC2Sq 1 2 1 1 2))) HammingAdj 1 := by
  let V : Bool → Vec d := fun b => if b then v else 0
  have hn : ∀ b, ‖V b‖ ≤ 1 := by intro b; cases b <;> simp [V, hv]
  have sl : IndividualSmoothLip (fun w b => @inner ℝ (Vec d) _ (V b) w) (fun _ b => V b) 1 1 := by
    refine ⟨fun b _ => hn b, ?_, ?_, ?_⟩
    · intro b x y
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hn b) (norm_nonneg _))
    · intro b x y; simp
    · intro b x y
      rw [← inner_sub_right]
      exact le_add_of_nonneg_right (by positivity)
  refine ⟨_, _, sl, ?_, spiderTranscriptMech_probZCDP (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) sl⟩
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  simp [V, hv0]

example : (-1 : ℝ) ≤ 3 * 1 / Real.sqrt (100 : ℝ) +
    12 * 1 * (1 : ℝ) ^ (1 / 5 : ℝ) * (1 / 100 : ℝ) ^ (2 / 5 : ℝ) +
    12 * 1 * (1 / 100 : ℝ) ^ (1 / 2 : ℝ) +
    4 * 1 * (1 : ℝ) ^ (1 / 3 : ℝ) * ((1 / 100 : ℝ) / Real.sqrt (1 / 100)) ^ (2 / 3 : ℝ) +
    4 * 1 * ((1 / 100 : ℝ) / Real.sqrt (1 / 100)) := by
  apply theorem1_throttled_explicit_rho (n := 100) (L := 1) (m := 1) (x := 1 / 100)
    (ρ := 1 / 100) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity)
```

```bash
a=/tmp/a11astra
cat DPTheory/Papers/Paper11_NonConvexSCO.lean "$a/sweep" > "$a/Audit.lean"
lake env lean -R "$a" -o "$a/Audit.olean" "$a/Audit.lean" > "$a/log" 2>&1
lake env bash -c 'export LEAN_PATH=/tmp/a11astra:$LEAN_PATH; lean -j2 /tmp/a11astra/Probes.lean'
```

</details>
