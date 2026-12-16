# Paper 1 audit: `Paper01_TwoTroppSoS.lean` against `prob01_book.tex`

Reviewer: `claude-fable-5-2`, independent. Date: 2026-12-16.
Lean file SHA-256: `27657f28…b66033` (8089 lines). TeX SHA-256: `e526e397…6d2b69` (1267 lines).
**L** means a line of the Lean file.

## Verdict: **MAJOR REVISION**

- **Theorem 1 and Corollary 1 are genuine.** The uniform width bound `14 d^{1/4} √(h ln 2h)` and the `1/ε²` odd-`k` XOR refutation bound are proved in full, for every `W` and every clause list. They assume only Grothendieck and Tropp, both stated correctly. I found no gaming, hidden side condition or vacuity. This part I would accept as it stands.
- **Theorem 2 (Vadhan 7.9) is not formalized.** The file has no algorithm `A_k`, no composed privacy theorem, no `1 − β` accuracy statement and no `n = o(d)` statement. It has correct but disconnected ingredients.
- **The file says otherwise.** The header and two docstrings claim composition and "establishing sublinear `o(d)` sample complexity". The theorem named after Vadhan 7.9 does not mention a dataset, a mechanism, privacy or error.
- **Nothing is unsound.** Every theorem is true as stated. The problem is what the Theorem 2 statements are said to mean.

| Class | Count |
|---|---|
| P0 (misleading claims; must fix) | 2 |
| P1 (major faithfulness or scope gaps) | 4 |
| P2 (minor) | 7 |

Both P0 items can be closed by relabelling. Closing P1-1 and P1-2 needs real mathematics.

## 1. Trust base and kernel hygiene: PASS

| Check | Result |
|---|---|
| `lake env lean` on the file | Exit 0, 0 errors, 0 warnings, 40 s, 2.4 GB |
| Grep for `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `partial`, `opaque`, `csimp`, `set_option`, macros | No hits in code; only the gate's own text and `#print axioms` lines |
| Hidden control or bidirectional characters | None |
| Declarations after the gate | None; the gate is the last command |
| 35 `#print axioms` lines | All give exactly `[propext, Classical.choice, Quot.sound]` |

**Is the gate exhaustive?** Yes. I compiled the module to a scratch path and read it back.

- It holds **611** constants: 505 theorems, 100 definitions, 2 inductives, 2 constructors, 2 recursors. That is the number the gate reports.
- It has 0 axioms, 0 opaque, 0 unsafe and 0 partial constants, and no theorem without a proof body.
- My own traversal of types and proof bodies, not `collectAxioms`, covered 57,424 constants including Mathlib and `DPTheory`. It reached only the three allowed axioms.

**Does the gate fire?** I ran its exact text on tampered files. It rejected `sorry`, `private … sorry`, a custom `axiom`, `native_decide` and `unsafe def`. It passed a `partial def` (P2-4).

I did not run `leanchecker`, as instructed. The proofs were kernel-checked during compilation only.

## 2. The two textbook hypotheses: both true and faithful

### `TroppMGS` (L148)

It matches Tropp 2015, Thm 4.1.1 and the paper's Eq. (2): `E‖Σ gᵢBᵢ‖ ≤ √(2 v(B) ln(d₁+d₂))`.

| Item | Finding |
|---|---|
| Variance `matrixVarianceParam` (L122) | `max(‖Σ BBᵀ‖, ‖Σ BᵀB‖)`, the correct pair |
| Norm | Mathlib's L2 operator norm, not the entrywise default |
| Dimension | `ln(d₁+d₂)` with `d₁+d₂ ≥ 2`, as in the paper |
| Degenerate shapes | An empty side gives norm 0, so the bound holds |
| Universe | `Type` only. This suffices for every use |

Checks:

- **Independent Lean proof of an infinite family.** For `Bᵢ = Eᵢᵢ` (`d × d`, every `d ≥ 1`) I proved `E‖Σ gᵢEᵢᵢ‖ ≤ √(2·1·ln(d+d))` without `TroppMGS`, and `v(B) ≤ 1`. I also proved the 1×1 case, `√(2/π) ≤ √(2 ln 2)`.
- **Monte Carlo** on 20 small families (scalar, diagonal, Ginibre, row-only, random rectangular). The largest ratio of mean to bound was 0.76.

### `GrothendieckBound` (L132)

It matches the paper: real scalars, unit vectors in any finite dimension, signs on both sides, and one constant `K_G < 1.783` chosen before all quantifiers. Krivine's bound is `π/(2 ln(1+√2)) = 1.78221…`, so the hypothesis is true.

- **Not vacuous.** From `GrothendieckBound` I derived `√2 ≤ K_G` in Lean, using the CHSH matrix. That is consistent with `< 1.783`.
- Numerically, CHSH gives 1.4142, and 150 random 5×5 matrices gave at most 1.18.

## 3. Definitions

| Definition | Result |
|---|---|
| `InKSoS` (L104) | Faithful to the paper's equivalent moment-matrix form. The paper's primary definition uses pseudoexpectations; that equivalence is not formalized |
| `ScopeSet`, `hCard` (L85-94) | Correct; `hCard = Σ C(d,j)` is proved |
| `sosWidth` (L4777) | Correct. `√W_U · g_U` with i.i.d. `g` is the law `N(0, W_U)` |
| `EncTriple`, `encodeScope` (L873) | Correct; injectivity, disjointness and union are proved |
| `Nmat`, `Xmat`, `Mij`, `YmatJ`, `Mcol`, `Mrow` | Match the paper, including all diagonal terms |
| `xorAlg`, `xorVal` (L5036-5044) | Correct, but see P2-2 |
| `empiricalParity`, `marginalQuery`, `rampLoss` | Match the paper |
| `expMechPMF score Δ Δ` in `queryDraw…` | Weight `exp(score/2)`, so `η = 1/2` as in the paper |
| `DPTheory.ZCDP`, `renyiDiv`, `ApproxDP`, `HammingAdj` | Correct and used correctly |

**Junk-value check.** A real `sSup` returns 0 on an unbounded set, and a Bochner integral returns 0 on a non-integrable function. Neither occurs here. Boundedness and integrability are proved (L1164, L1261). I also proved `|g_V| ≤ sosWidth δ_V g`, so the functional is not degenerate.

## 4. Theorem-by-theorem comparison

| Paper | Lean | Status |
|---|---|---|
| Step 1, encoding | `encodeScope_props`, `_injective`, `_symmDiff` | Full |
| Step 2, two peels, each `< 3 d^{1/4}√h` | `peelAB/AC_expectation_bound` | Full, given Grothendieck |
| Gaussian maximum bound | `gaussian_max_bound` | Full, no hypothesis |
| Eq. (4), SoS Cauchy–Schwarz | `weighted_sos_cauchy_schwarz` | Full |
| Eq. (5), mean term; trace bounds | `mean_contribution_eq_and_le`, `trace_precond_le` | Full |
| Eq. (6), pointwise bound | `step3_pointwise_Z_sq_bound` | Full, for every `g` |
| Rotation and decoupling | `Xmat_rotation_decoupling`, `measurePreserving_rot45Vec_stdGaussian`, `step4_jensen_decoupling_bound` | Full |
| Four contractions `≤ 1/λ` | `contraction1` to `contraction4` | Full; the mixed blocks use the rank-one argument |
| **Theorem 1** | `theorem1_uniform_weighted_sos_width` | **Full**, same constants |
| Theorem 1, `k = 3` | `theorem1_k3_bound` | Full |
| **Corollary 1**, probability statement | `corollary1_semirandom_odd_k_xor` | **Full**, same constants |
| Corollary 1, runtime | none | Absent (P1-4) |
| Fourier expansion, error transfer | `marginalQuery_eq_fourier`, `marginalQuery_error_of_parity_error` | Full |
| Pure DP to zCDP, zCDP to approximate DP, product Gaussian | `pureDP_to_zcdp_pmf`, `zcdp_to_approxDP`, `renyiDiv_pi_gaussianReal` | Full |
| One query draw; one Gaussian release | `queryDraw_pureDP_and_zcdp`, `weighted_gaussian_zcdp` | Full, for fixed history and fixed weights |
| **Adaptive zCDP composition** | none | **Absent** (P0-2, P1-1) |
| Budget arithmetic, TV transfer | `theorem2_zcdp_budget_and_approxDP_conversion` | Full, but the composed zCDP is assumed |
| Accuracy Step 1 | `weighted_sos_projection_optimality`, `empirical_ramp_loss_le_eighth` | Deterministic parts only; Borell–TIS is assumed |
| **Accuracy Step 2, generalization** | none | **Absent** (P1-2) |
| Accuracy Step 3, boosting | `theorem2_boosting_median_accuracy` | Potential argument full; median step is empty (P1-3) |
| **Theorem 2, end to end** | none | **Absent** (P1-1) |
| `n = o(d)` | none | Absent (P0-1) |
| App. B finite precision; App. C obstruction | TV transfer lemma only; none | Absent (P1-4) |

**Corollary 1.** The Rademacher-to-Gaussian step is real: the `√(π/2)` factor comes from a proved `E|g| = √(2/π)` and sign symmetry. Grouping repeated scopes is a proved identity of laws. `mcdiarmid_rademacher` has the right exponent, `exp(−2s²/(mc²))`. The Lean statement is slightly stronger than the paper: scopes may have any size from 1 to `k`, and any `ε > 0` is allowed. The extra `1 ≤ m` is implied by the threshold.

## 5. Findings

### P0: must fix

**P0-1. `theorem2_vadhan_7_9_sample_complexity` (L7901) does not state Vadhan 7.9, and its docstring describes a proof that is not there.**

The conclusion is three inequalities:

1. The Theorem 1 width bound, for an arbitrary `W`.
2. `n_priv ≤ n`.
3. `n_acc ≤ n`.

Items 2 and 3 are arithmetic consequences of the hypothesis `hn_ge`. There is no dataset, mechanism, privacy, accuracy, probability or `o(d)`.

- **False claim 1.** The docstring says the proof combines Theorem 1 "with `theorem2_zcdp_budget_and_approxDP_conversion` and `empirical_ramp_loss_le_eighth`". The compiled proof uses neither. Its transitive closure does not contain `ApproxDP` or `ZCDP` at all.
- **False claim 2.** "establishing sublinear `o(d)` sample complexity for `3`-way marginals!" No statement in the file is asymptotic.
- **Parameters are untied.** `T` is free, with no `T ≥ 11 ln m_Q`. `S` is bounded only above. I instantiated the theorem with `S = T = 1` for every `d`, where the algorithm could not work.
- The header repeats the claim at L69-70.

*Fix:* rename it, for example `vadhan_parameter_thresholds_k3`, and describe it as arithmetic on thresholds. Remove "establishing" and "`o(d)`" until a theorem states them.

**P0-2. The file claims a privacy composition proof that does not exist.**

- The header (L64-66) lists "self-contained proofs of … product `ZCDP` composition directly over `DPTheory`". **No zCDP composition theorem exists** in this file or in `DPTheory`, whether product, sequential or adaptive. The nearest result is the Rényi divergence of a product of Gaussians.
- The docstring at L7455-7460 says "the total composed zCDP budget across `S T` query draws and `T` Gaussian releases satisfies…". In the statement, that total is the **hypothesis** `hM_zcdp`, for an abstract `M` on an abstract type with an abstract adjacency. Nothing links `M` to the query draws or Gaussian releases.
- I instantiated the theorem with the constant mechanism on `Unit`. It is a correct lemma about numbers, not about the algorithm.

*Fix:* correct both texts and say that the composed zCDP bound is assumed.

### P1: major gaps

**P1-1. The algorithm and its privacy are not formalized.** `A_k` is never defined: no interleaved transcript, no `S`-fold draw, no projection post-processing, no `n < n_priv` fallback. Only single steps are certified. This answers the brief's question: the file proves privacy of *parts*, not of the adaptive boosting algorithm.

*Fix:* prove adaptive zCDP composition for Markov kernels, define the transcript as an iterated kernel, then discharge `hM_zcdp`.

**P1-2. The probabilistic half of the accuracy proof is missing.** Nothing in Section 6 states a probability.

- Borell–TIS concentration is assumed, as `hproj` (L7674).
- Step 2, uniform generalization from `Ŵ` to `W`, is absent entirely. This covers symmetrization, Ledoux–Talagrand contraction, the second use of Theorem 1 and McDiarmid.
- Its conclusion is assumed, as `hround ≤ 1/4` (L7723).
- The union bound and the final `1 − β` are absent.

So Theorem 1 never feeds into any accuracy conclusion.

**P1-3. The median step is a tautology.** In `theorem2_boosting_median_accuracy`, part 1 proves `P U` (fewer than `T/2` bad rounds). Part 2 assumes `∀ U, P U → |Tbar U − μ_U| ≤ α` and concludes `|Tbar U − μ_U| ≤ α`. That is modus ponens. `Tbar` is never tied to a median of the `That t U`, and the assumption refers to the private `μ(D)`. The docstring partly admits this, but the theorem is named and advertised as a median result.

*Fix:* this is easy. The following compiles against the module and covers both odd medians and the average of the two middle values:

```lean
def IsMedian {T : ℕ} (x : Fin T → ℝ) (v : ℝ) : Prop :=
  T ≤ 2 * (Finset.univ.filter fun t => x t ≤ v).card ∧
  T ≤ 2 * (Finset.univ.filter fun t => v ≤ x t).card

theorem IsMedian.abs_sub_le {T : ℕ} {x : Fin T → ℝ} {v μ α : ℝ} (hm : IsMedian x v)
    (hc : ((Finset.univ.filter fun t : Fin T => α < |x t - μ|).card : ℝ) < (T : ℝ) / 2) :
    |v - μ| ≤ α := by
  have hc' : 2 * (Finset.univ.filter fun t : Fin T => α < |x t - μ|).card < T := by
    have : (2 * (Finset.univ.filter fun t : Fin T => α < |x t - μ|).card : ℝ) < T := by linarith
    exact_mod_cast this
  by_contra h
  rcases lt_abs.mp (not_le.mp h) with h | h
  · have : (Finset.univ.filter fun t => v ≤ x t).card ≤
        (Finset.univ.filter fun t : Fin T => α < |x t - μ|).card := by
      refine Finset.card_le_card fun t ht => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    have := hm.2; omega
  · have : (Finset.univ.filter fun t => x t ≤ v).card ≤
        (Finset.univ.filter fun t : Fin T => α < |x t - μ|).card := by
      refine Finset.card_le_card fun t ht => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    have := hm.1; omega
```

Then replace `hmed` by `∀ U, IsMedian (fun t => That t U) (Tbar U)`.

**P1-4. The header does not disclose scope.** It lists Grothendieck and Tropp as *the* explicit hypotheses. The Theorem 2 chain also assumes `hM_zcdp`, `htv`, `hproj`, `hround` and `hmed`. The following are missing with no notice:

- Polynomial runtime and the SDP solver, for both Corollary 1 and Theorem 2
- Appendix B (finite precision), apart from the TV transfer lemma
- Appendix C (KMOW obstruction)
- The sample bound for general odd `k`; only `k = 3` thresholds appear
- Output size and query time

*Fix:* add a "Not formalized" section to the header.

### P2: minor

- **P2-1. Weaker confidence term, not flagged.** The Lean threshold charges `T^{3/2} √ln(4T/β′)`. The paper charges `(α T^{3/2} + T^{1/2}) √log(T/β)`. Lean asks for more samples on that term, by a factor `T/(αT+1) < min(T, 1/α)`.
- **P2-2. `xorVal` bridge missing.** The docstring calls it the "maximum fraction of satisfied clauses", but it is defined as `1/2 + sup/(2m)`. The per-assignment identity with the paper's indicator average is true, and I proved it in a probe. Add it.
- **P2-3. False use claim.** The header (L67) says the file connects to `DPTheory.gaussianMech_zcdp`. That name appears only in the header.
- **P2-4. Gate blind spot.** It tests `isUnsafe` but not `isPartial`, so a `partial def` passes. None exists here.
- **P2-5. Not in the default build.** `DPTheory.lean` does not import `Papers`, so plain `lake build` never compiles this file or runs its gate.
- **P2-6. `corollary1_k3_bound` drops a clause.** It omits the `algHat` part that the general corollary has.
- **P2-7. Wording.** "Optimal-ε" for Corollary 1 relies on Appendix C, which is absent. "Smooth ramp loss" is Lipschitz, not smooth. Drop the exclamation marks.

## 6. Conditions for acceptance

| To reach | Required |
|---|---|
| **MINOR REVISION** | Fix P0-1 and P0-2, apply the P1-3 patch, and add the P1-4 scope section. Theorem 2 must then be described as "verified ingredients", not as a result |
| **ACCEPT with the Vadhan 7.9 claim** | Also close P1-1 and P1-2, then prove one theorem: there is a mechanism that is `(ε, δ)`-DP *and* has `ℓ_∞` error at most `α` with probability at least `1 − β` |

## 7. Limits of this audit

- I checked every statement listed in the brief and the definitions it depends on. I read proofs selectively and relied on the kernel for the rest.
- I reviewed the TeX as the specification, not as a paper under review. I did not look up the cited works online; the Tropp and Krivine constants were checked from memory, by the probes and by calculation.
- No `.lean`, `lakefile.toml` or `lean-toolchain` file was changed. Scratch probes were kept outside `lean-dp/`.
