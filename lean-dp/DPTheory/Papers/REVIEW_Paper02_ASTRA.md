# Paper 02 | Lean 4 and mathematical faithfulness review

**Verdict — MAJOR REVISION.** The kernel check passes. The predictor inequalities and the discrete tightness witness are substantive. The blocking issue is the claim of a full perturbed-reveal barrier. The last conjunct of the headline theorem assumes the two attacker bounds that the paper needs to derive. No protocol, induced attack probabilities, or theorem connecting the two appears in the statement.

Line numbers below refer to [Paper02_TwoPartyCDP.lean](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper02_TwoPartyCDP.lean) (L) and [prob17_book.tex](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob17_book.tex) (T). This review distinguishes the file's stated aim of formalizing mathematical components (L18) from a full proof of each paper theorem.

| Headline | Lean | Paper | Finding |
|---|---|---|---|
| `theorem1_randomized_threshold_predictor` | 1209–1397 | 155–182, 190–289 | Both constants and the probability experiment match for finite side information and finite uniform oracle tapes. General distributions and resource claims remain open. |
| `theorem1_specialization_2n` | 1402–1450 | 183–187 | All four probability bounds hold, including strict comparisons. The six-times-dimension query count is in a comment. |
| `erasure_capacity_from_quarter_root_error` | 1516–1552 | 296–327 | Correct upper-bound arithmetic for Eq. (7). No construction of valid integer parameters or OT implication. |
| `theorem3A_fejer_tightness_barrier` | 2815–3182 | 372–419 | Correct strict advantage for an explicit pure-DP integer witness. Different proof from the continuous one. The direct application to the finite predictor and cost claim are missing. |
| `theorem3B_perturbed_reveal_barrier` | 4203–4234 | 624–648, 653–755 | Legitimate ingredients for the integer variant. Fails to state or prove the universal attack. |

## P0 — The universal attack is missing

**L42–48, 4176–4188, 4190–4234 versus T624–648, 664–732.** The paper fixes a channel, quantifies over every admissible protocol, then constructs attackers with actual erasure advantage and prediction success satisfying `p + q ≥ 1 − η`. Lean returns six conjuncts. L4209–4224 give two marginal privacy guarantees, a scalar noise tail, and separate bounds for an i.i.d. sum and a uniform fixed-sum slice. L4225–4226 quantify over three fresh reals and conclude only

```text
0 ≤ β → β ≤ 1 →
β(1 − η/4) − η/4 ≤ p → (1 − β) − η/4 − η/4 ≤ q →
1 − η ≤ p + q.
```

The proof at L4227–4234 constructs each conjunct independently. L4182–4188 use only real arithmetic. Even the valid deterministic error decomposition at L4147–4174 is absent from that proof. There is no definition making β the mass of large perturbations, p the difference in detector rates or q the success probability on erasure. Adding range hypotheses on p and q cannot repair this.

**Checked separation.** For η = 1/4 and p = q = 0, Lean proves the entire displayed implication for every β together with the negation of its conclusion. The premises cannot both hold for these p and q. With β = p = q = 1/2 the premises hold, so the scalar lemma itself has genuine instances. This diagnoses the missing inference. It gives no counterexample to the paper or to the Lean implication.

**Why conditioning matters.** L3930–4054 and L4060–4141 control each fixed subset S under a uniform law on a slice. They cannot simply be averaged with an arbitrary S chosen from the hidden signs. On the nonempty slice m = 4, W = 0 choose S(v) to contain exactly the positive coordinates. Then |S| = 2 and the squared deviation is always 4, exceeding 2. Lean checked the finite claim below. This choice is deliberately outside Bob's allowed information. T708 supplies the reason legal adaptive choices avoid this failure. The Lean file supplies no such reason.

**Required repair, in dependency order**

1. At L3267–3358 define one joint experiment on independent uniform X,Y, independent vector noise ξ and scalar noise e. Send the **same** z to both parties. Prove the two view projections, using L3288 for symmetry, and express accuracy as the channel event in T136. The current two marginal mechanisms are consistent with that coupling but do not specify it.
2. Formalize T624–632. Use an arbitrary independent mask law, a fair erasure bit, and an arbitrary stochastic reply depending only on Y,z,R,X_R and fresh coins. Restrict its input type or prove invariance under changes to hidden X with the visible inputs held fixed. Include the honest branch and Alice's output. Define the two attackers from their respective views, then define β,p,q from this experiment as in T670, 675, 696–699 and 703, 727–730.
3. For Alice, condition as at T677. Show the reply fixes the signs multiplying ξ without revealing ξ. Apply sign symmetry and projection (L2427–2448, 2747–2806) and L3712–3775. Integrate both branches to derive L4184. Handle zero-probability conditioning events by summing over positive-mass fibers or using almost-everywhere statements.
4. For Bob, group by R,Y,X_R,W,e and local coins as at T708. Prove the hidden product vector is uniform on the nonempty slice and S constant within each fiber. Derive `d_H ≤ τ(m) ≤ τ(n)` on E₁. Apply L4060 inside those fibers and sum to get the joint bound on E₁ ∩ E₂ᶜ. Combine L4147 with the **unconditional** tail of e and the union bound at T724–730. Conditioning on E₁ can bias e because Bob sees z. Derive L4185 and apply L4182 with the same β as Alice.
5. Export the resulting protocol theorem without hp or hq as inputs, with a cost statement if claiming linear time. Until then rename L4203 to indicate a collection of lemmas and remove “Full Bundled Certificate” at L4190 and the unconditional attack claim at L46–48.

## P1 — Missing cases and weaker statements

### 1. Zero hidden coordinates are allowed

L3712, 3930, 4060, 4147, 4213 and 4220 require m > 0. T629 permits the all-revealed mask with probability one even for positive n. T672, 679, 703 and 715–724 explicitly handle m = 0. Here d_H = τ = 0, Alice's strict comparison is false, and Bob must output 0. Lean's total division makes the unguarded positive-m formula return e in this case. With e = 1001 and ℓ = 1 that formula fails the target although Alice outputs 0. This is a risk in extending the formula, not a bug in the guarded lemma. Add a separate branch, prove success one and false-positive rate zero there, and test the point mass on the all-revealed mask.

### 2. The finite predictor does not cover the paper's arbitrary side information

L811, 814–816, 885–889, 1061–1062, 1209–1220 and 1402–1417 versus T160–176. The joint PMF can correlate Z and W arbitrarily, but `[Fintype W]` restricts its support to a finite type. For example, a string of k zeroes with mass 2⁻⁽ᵏ⁺¹⁾ for each k ≥ 0 is allowed by the paper. Even the witness at L2820 has type `Fin n → ℤ`, infinite for n > 0. The independent probe rules out a Fintype instance at n = 1. An individual integer vector admits finite encoding, which does not imply a finite output alphabet.

Replace the outer finite sum with bounded expectations under a PMF on countable side information or prove a finite-support approximation theorem with a limit argument. For this particular witness an alternative is to clip the output at a finite level, use post-processing, and bound the advantage loss by twice the clipping probability within the strict margin L3161–3171. Bundle privacy, mask dependence and advantage for the same witness. L811 also fixes one nonempty finite uniform Ω for all oracle calls. This captures deterministic and bounded fair-tape oracles. To cover general randomized oracles, allow an input-dependent Bernoulli kernel or justify a reduction. The finite uniform restriction alone cannot represent an irrational success probability.

### 3. Resource claims have no formal cost model

L532, 591, 849–870, 1399 and 2727–2730 versus T155–171, 183 and 374. `alg1Run` is a noncomputable real-valued comparison model returning an optional bit. Its three batches have the right shape. The theorem does not count executed calls, generate the masks and J from fair bits, or bound time. Implement integer numerator comparisons with doubled thresholds `2J+1`, prove equivalence, and instrument exactly 3s calls, including 6n at s = 2n. Exhibit the bijections from n−1 bits per mask and ceil(log₂ s) bits for J. Keep oracle randomness separate. Prove the requested running time in a specified model or limit the claim to distributional correctness. The integer distinguisher is a single masked sum. Its linear arithmetic operation count should be distinguished from bit complexity on unbounded integers.

### 4. The quarter-root result stops at a numerical inequality

L1512–1552 assume the upper bounds on E and L and conclude the upper bound on AEL². T314–325 also produces integers and proves 1 ≤ k. Lean allows negative E, zero L and n = 0. For A = E = η₁ = n = 1, ε = L = 0 the premises hold and k = 0. Conversely A = E = L = η₁ = 1, ε = 0, n = 10⁸ gives k = 1 and upper bound 2. The latter is a witness for the lemma's domain, not the paper's choice of A. The algebra is valid in both cases. Add a corollary constructing the rounded L, Taylor-based E and positive natural k in the large-n regime, proving both endpoints and k ≤ n.

L1464–1510 proves the information-theoretic inequality for a deterministic measurable coordinate-oblivious predictor. Independent tapes can be folded into the view with a privacy-preservation lemma. L1558–1655 proves a scalar gap, with n > 0 forced at L1571 by k ≥ 1. L1564 uses strict γ > 1/(500k) whereas T340 chooses equality below a strictly larger advantage. Either weaken that premise or explicitly choose an intermediate γ. The hybrid, collision and sampling-error arguments of T329–354 are missing. No computational DP ensemble, Bob security proof, or AWEC-to-OT compiler appears here (T296–311, 431–616). Keep the Eq. (7) label and treat a full OT theorem as separate work. The introduction already limits Section 2 to components.

### 5. State the scope of the integer barrier explicitly

L3232–3263 and 4204–4206 correctly match T736–755. They require a bound on floor(ℓ), stronger than the continuous hypothesis T640. For n = ε = 1, η = 1/4, ℓ = 27.9 the continuous threshold 4 ln 1000 ≈ 27.631 and the smaller quarter-root threshold both hold, while floor(ℓ) = 27 fails. Preserve the floor for this construction. Supply a separate continuous proof for the precise T635 theorem or explicitly target only T738. No truncated MPC result from T756 follows. The absence of η < 1/2 is harmless for these component inequalities, though η ≥ 1 makes the intended final probability target trivial. Use the paper's interval in the protocol corollary.

## Detailed checks of the positive results

**Predictor.** L63–152 separate ±1 signs from 0/1 indicators, use actual coordinate flips and enforce masked dependence for every tape. L155–404 compute uniform averages and the variance of independent weighted samples. L411–529 fix M internally, with s ≤ M < 2s for s > 0, correct zero-based heavy indices, weight sum one and squared sum (3M−2s)/M² ≤ 2/M. L532–629 use the strict midpoint test, correct orientation and abstention on ties. L630–805 split masks and derive the degree-one bound by a nonnegative residual square. These match T159–165, 199–218 and 233–247.

L849–881 overwrite i before **every** oracle call, including the baseline with true. The equality proof holds even for an arbitrary F when the tape, masks, w and other coordinates are fixed. The original zᵢ occurs in the scoring and analysis, not as the bit passed to F. This is extensional noninterference, with no machine trace claim. L885–957 average independent batches and one shared baseline, integrating J exactly. L960–1057 justify the baseline substitution, bias–variance and Jensen bounds. L1131–1200 obtain the factor two from Rᵢ = 1. L1213–1216 put absolute value outside the expectation. L1221–1397 use the correct error and hit orientation. L1418–1450 use M ≥ 2n, without assuming 2n is dyadic.

The guards on n,s,Ω and conditional masks (L632) prevent empty averages here. A normalized joint PMF rules out empty W. Allowing negative γ weakens the requested lower bound for those extra inputs only. For a nontrivial instance take Z all positive, W and Ω singleton, and F testing whether every revealed sign is positive. The flip advantage is 1/2, since exactly masks containing I detect the flip. Both candidate estimates and the baseline are deterministic and the predictor always hits. At n = 16, s = 32 the claimed hit lower bound is positive. No impossible hypothesis is needed.

**Fejér witness.** L1666–1977 define the normalized squared exponential sum and prove the triangular Fourier coefficients for N > 0. L1979–2039 handle sinc at zero separately. L2042–2239 start from the actual PMF cosine series, justify summability and compute the complex and real functions. For r = exp(−α) in (0,1), the ratio is (1−r)² / ((1−r)² + 4r sin²(θ/2)), with positive denominator. L2273–2321 prove the continuous comparison. L2326–2448 construct the probability product and its pushforward, using sensitivity two and parallel privacy. L2449–2585 justify the product transform and integral interchange. L2589–2725 lower-bound the integral by min(1, ε/(2√m))/π for m > 0.

L2729–2745 use the paper's integer threshold |r|−1 and prove masked dependence. L2747–2962 identify both signed sum laws. Atoms matter. The difference on Rᵢ = 1 is P(S = −1) + P(S = 0), equal by symmetry to E[max(0,1−|S|/2)] (L2963–3077). Using the continuous equality P(|S| ≤ 1) from T397 would overcount +1. L3078–3182 average over the half of masks containing i, obtain the strict constant and avoid division by zero for empty masks. Privacy at L2387 is for the exact mechanism used at L2823. This is a valid alternative witness to the existential claim. The continuous Fourier identity, rounding analysis and asymptotic statement at T399–419 are separate claims.

**Channel and moments.** [Defs.lean](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Defs.lean) lines 78–79, 228–243 use Hamming distance ≤ 1, measurable events, probability normalization and nonnegative budgets for ProbPureDP. [Mechanisms.lean](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Mechanisms.lean) lines 697–698, 759–769 define the normalized two-sided geometric and additive PMF with rate budget/sensitivity. Thus L3267–3348 really give Alice independent rates ε/4 and 1/ℓ′, and Bob the scalar rate 1/ℓ′. The scalar privacy cost 2/ℓ′ ≤ ε/2 follows from ℓ′ ≥ 4/ε. The probability instances and composition rule exclude a zero-measure shortcut. L3353–3388 prove the strict scalar tail using the positive floor and factor 2r/(1+r) < 1. Transfer to the output event is still needed.

L3194–3229 and 3392–3647 establish second moments, integrability and symmetry-based mean zero. L3651–3775 correctly use strict one-sided tails, including the strict miss-event inclusion at L3761–3764. L3780–4054 require nonempty slices for probabilistic claims, handle m = 1 and d = 0 separately and compute the finite-population correction at L4012–4023. L4060–4141 derive the constant 128 and bound actual bad-set cardinality. L4147–4174 use d ≤ m to bound the noise coefficient. These results have ordinary instances. For example n = m = 4, W = 0, ε = 1, η = 1/4, ℓ = 28 and a singleton subset satisfy the relevant bounds. For ε = 32 with the other values unchanged, τ(4) = 1 and two changes trigger the detector. The gaps arise when transferring these facts to the protocol.

## P2 — Precision and maintenance

- L155–156 and 3784–3785 totalize empty averages to zero. The probes verify this on Fin 0 and the impossible slice (1,0). L1474–1476 explicitly discharge the empty-coordinate case by simplification. Require n > 0 on the probability-facing Fact 1.1 corollary and document the raw averaging convention. Keep the existing nonemptiness guards.
- L1666–1672 permit N = 0 with kernel zero. The coefficient result L1845 requires positivity and the witness uses N = 2. Document this convention. L3926–3933 mention an exact formula that is local to the proof at L4013. Export that equality if it is intended as an API result.
- Keep L4298–4313 last. A later declaration would fall outside this snapshot. Consider a CI check of placement or independent post-elaboration enumeration.

## Kernel, coverage and reproducibility

Lean 4.37.0, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d. The requested command exited 0 without warnings or errors.

```sh
export PATH="$HOME/.elan/bin:$PATH"
cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp
lake env lean DPTheory/Papers/Paper02_TwoPartyCDP.lean
grep -nE '\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|partial|opaque)\b' DPTheory/Papers/Paper02_TwoPartyCDP.lean
```

Only diagnostic strings matched at L4305, 4309, 4312 and 4313. The 48 explicit axiom prints at L4243–4296 are a sample. The actual gate checks all **415** local declarations, rejects unsafe constants and tests each transitive axiom against exactly `{propext, Classical.choice, Quot.sound}`. An independent enumeration via `env.getLocalConstantInfos` after the gate found **415 names, zero missing** from `env.constants.map₂`. No later declarations exist in the reviewed file. Three isolated stdin controls with the same imports and gate each exited 1 for an unused private axiom, an unused unsafe definition, and an unused private proof containing sorry (sorryAx). Imported code is covered through dependencies of local constants, without independently reviewing every unrelated import, rebuilding Lean, or replaying all imported proofs.

All probes used text under /tmp and Lean stdin. The corrected probe suite appended to the original source exited 0. The adaptive example was checked separately using the original imports and sign definitions. Here are the two central checks for reproduction in the opened Paper02 namespace with its existing scopes.

```lean
example : (∀ β : ℝ, 0 ≤ β → β ≤ 1 →
    β * (1 - (1/4:ℝ) / 4) - (1/4:ℝ) / 4 ≤ 0 →
    (1 - β) - (1/4:ℝ) / 4 - (1/4:ℝ) / 4 ≤ 0 →
    1 - (1/4:ℝ) ≤ 0 + 0) ∧ ¬ (1 - (1/4:ℝ) ≤ 0 + 0) := by
  constructor
  · intro β h h' hp hq
    exact theorem3B_perturbed_reveal_barrier_tradeoff h h' (by norm_num : (0:ℝ) < 1/4) hp hq
  · norm_num

example : ∀ v : SignVec 4, (∑ i, signInt (v i)) = 0 →
    let S := Finset.univ.filter (fun i => v i = true)
    S.card = 2 ∧ (∑ i ∈ S, signInt (v i)) ^ 2 = 4 := by
  decide +kernel
```

Reviewed Lean SHA-256 `e81b7849db0bc115ccdbbeb653d4c294c6ec2093d667c19bb1f8a2f0b2b89d38`. TeX SHA-256 `40e468bf5aa98bb99ea650228d7ee6f76190418c58a07d9c395fae5ca5865c5a`. No Lean files were edited.
