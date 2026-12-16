# Paper 8 audit: `Paper08_TurnstileCountDistinct.lean` against `prob10_book.tex`

Reviewer: `claude-fable-5-2`, independent. Date: 2026-12-16.
Lean file SHA-256: `94d80265…3973ee386` (9667 lines). **L** means a line of the Lean file, **T** a line of the TeX file.

## Verdict: **MAJOR REVISION**

- **Theorems 1 and 2 are genuine.** Both are proved in full, with correct quantifiers, explicit mechanisms and the probability-guarded DP predicate. I found no gaming, no hidden hypothesis and no vacuity in either.
- **Theorem A.1(2) is vacuous as stated.** Its conclusion uses `PureDP`, which accepts the zero measure. The zero measure proves the exact statement, and also proves it with error 0 and failure probability 0. The mechanism built in the proof is fine; the theorem does not say so.
- **The header has no scope section.** Three of the paper's four advertised companion results are missing, and the file never says so.

| Class | Count |
|---|---|
| P0 (must fix) | 1 |
| P1 (major faithfulness or scope gaps) | 2 |
| P2 (minor) | 8 |

The verdict follows from a named theorem being vacuous, not from the amount of work. P0-1 needs one changed conjunct and P1-1 needs a docstring. With those two fixed and P1-2 at least disclosed, I would accept.

## 1. Trust base and kernel hygiene: PASS

| Check | Result |
|---|---|
| `lake env lean` on the file | Exit 0, 0 errors, 0 warnings, 2m02s. Two `ring` info messages (P2-8) |
| `DPTheory` library build | Up to date (`lake build --no-build`) |
| Grep for `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `partial`, `opaque`, `csimp`, `set_option`, macros | No hits in code; only the gate's own text and `#print axioms` lines |
| Hidden control or bidirectional characters | None |
| Declarations after the gate | None; the gate is the last command |
| 30 `#print axioms` lines | All give exactly `[propext, Classical.choice, Quot.sound]` |

**Does the gate cover all 937 declarations?** It visits all 937 but checks the axioms of 935. It skips two names ending in `.ctorIdx._impl` and still counts them as checked. Both are compiler-generated unsafe helpers for the two enum-like types, and they are harmless.

**My own sweep covers all 937.** I compiled a byte-identical copy to `/tmp` and read the module back.

- It holds 736 theorems, 192 definitions, 2 inductives, 5 constructors and 2 recursors. There are 0 axioms and 0 opaque constants.
- My own traversal of types and proof bodies, not `collectAxioms`, covered 52,466 constants including Mathlib and `DPTheory`. It reached only the three allowed axioms.

**Does the gate fire?** I ran its exact text on tampered files. It rejected `sorry`, `private … sorry`, a custom `axiom`, `native_decide` and `unsafe def`. It passed a `partial def`, and it passed a `sorry` named `a.ctorIdx._impl` (P2-6).

I did not run `leanchecker`, as instructed. The proofs were kernel-checked during compilation only.

## 2. Definitions

| Definition | Result |
|---|---|
| `TurnstileStream`, `mult`, `activity` (L47-110) | Correct. Indexing matches: step `t` in the paper is `mult x t` |
| `PresenceMode`, `presenceBool` (L52, L186) | Correct for both modes |
| `IsStrictTurnstile` (L182) | Correct; holds at every prefix |
| `distinctCount` (L324) | Correct over any universe. Independence from the summation set is proved |
| `flippancy`, `totalFlippancy` (L390, L415) | Correct, but no theorem uses them (P2-7) |
| `EventAddRemoveAdj` (L429) | Correct; also reflexive, which is harmless |
| `EventReplaceAdj` (L434) | Correct: Hamming distance at most 1 |
| `ItemAddRemoveAdj` (L439) | Broader than the paper, in the safe direction (P2-5) |
| `IsOnlineMech` (L445) | Correct prefix causality. A clairvoyant mechanism is rejected (probe B) |
| `HasAddError` (L451) | Correct for probability measures, but the zero measure satisfies it at any error (P0-1) |
| `AdmitsPolySavings`, `CoreAdmitsPolySavings` (L461, L473) | Faithful in general mode. See P1-2 for strict mode and P2-1 for the constant |

**The Theorem 2 predicates are not degenerate.**

- They are not trivially true. I proved `¬ CoreAdmitsPolySavings b mode 1` for both models and both presence modes (probe B).
- They are guarded by `ProbApproxDP`, so the zero-measure trick of P0-1 fails here.
- The core universe has `⌈T^{1/3}⌉` items, so a constant output already gives error `O(T^{1/3})`. Requiring `c' > 0` therefore asks for exactly the improvement the paper asks for.
- The constant `C` is chosen before `T`, and `c` before `ε, β, d`, as in the paper.

## 3. Theorem-by-theorem comparison

| Paper | Lean | Status |
|---|---|---|
| Lemma 2, threshold-indicator trick (T269) | L2178, L2221, L2359 | **Faithful.** All four norm bounds. The infinite-sum form covers add/remove only |
| **Thm 1, two-phase barrier (T250)** | `theorem1_twoPhase_barrier` L3013 | **Faithful** for add/remove adjacency. Explicit constant 128 |
| **Thm 2, core equivalence (T370)** | `theorem2_core_equivalence` L7444 | **Faithful** in general mode; strict mode differs (P1-2) |
| Thm A.1(1), approximate DP (T561) | `theoremA1_checkpoint_approxDP` L8081 | **Faithful**, online, item and event level |
| Thm A.1(2), pure DP | `theoremA1_checkpoint_pureDP` L8304 | **Vacuous statement** (P0-1) |
| Thm D.1(1), deconvolution (T983) | L8605, L8703 | Unbiasedness faithful. Variance given as a second moment, limit omitted (P2-4) |
| Thm D.1(2), parity bound | `theoremD1_2_parity_fourier` L9064 | **Faithful**, both inequalities |
| Cor D.2 (T1033) | `corollaryD2_unconditional_parity` L9482 | **Faithful**, including `< 0.86` |
| Thms A.2, A.3, Cor A.4, Thm A.5, Thm B.1, Thms C.1, C.2, Thm D.1(3) | none | **Missing and undisclosed** (P1-1) |

### Theorem 1

- Privacy and accuracy concern the same explicit `twoPhaseMech`, which does not depend on `β` or on the private stream.
- Obliviousness is modelled properly: the public stream is fixed before the mechanism, and the noise is fresh.
- The hypotheses are exactly the paper's: `T ≥ 2`, `ε ∈ (0,1]`, `δ ∈ (0,1/2)`, `β ∈ (0,1)`. An empty Phase 1 or Phase 2 is allowed.
- The logs are `log(2/δ)` and `log(4T/β)`. I proved they are at most 2 and 3 times the paper's `ln(1/δ)` and `ln(T/β)` (probe D).

### Theorem 2

- `coreReducedMech` (L6532) is the paper's construction: zero-suppressed AboveThreshold, then the light tree and the heavy oracle. It uses discrete Laplace noise in place of continuous.
- `coreReducedMech_isOnline`, `_probApproxDP` and `_hasAddError` are all used in the final proof with every hypothesis discharged.
- The handoff lemmas are not vacuous. At `T = 20`, `w = 16`, I exhibited a good activation vector with one activated item, and the handoff stream then has distinct count 1 (probe D).
- Adjacency is preserved for every good `s`, with no extra condition on the sign of the count.

### Theorem D.1(2) and Corollary D.2

`IsStepShiftPureDP` is proved equivalent to `PureDP` of `x ↦ x + Z`. It is satisfiable for every `T ≥ 1` and `ε > 0`, by i.i.d. discrete Laplace noise at rate `ε/T` (probe D). Here `Z` is a `PMF`, so P0-1 does not apply.

## 4. P0: must fix

### P0-1. Theorem A.1(2) is satisfied by the zero measure (L8304-8313)

The theorem says there is an `M` with `IsOnlineMech M`, `PureDP M …` (twice) and `HasAddError M …`. Nothing requires `M x` to be a probability measure.

`fun _ => 0` meets every clause, because each clause only bounds a measure from above. Probe A proves the file's exact statement this way, and also a much stronger one:

```lean
theorem A12_vacuous (mode) (ε α β : ℝ) :
    ∃ M, IsOnlineMech M ∧ PureDP M ItemAddRemoveAdj ε ∧ PureDP M EventAddRemoveAdj ε ∧
      HasAddError M mode false α β :=
  ⟨fun _ => 0, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => by simp,
    fun _ _ => by simp⟩
```

It gives 0-DP with error 0 and failure probability 0, for every `T`. So the Lean theorem says nothing about private counting. `Defs.lean` warns about this exact case at `PureDP`, and A.1(1) avoids it by using `ProbApproxDP`.

**Fix.** Replace both `PureDP` conjuncts with `ProbPureDP`. The proof already builds genuine probability measures: a Dirac measure in one branch and `checkpointPureMech` in the other. I checked that `checkpointPureMech` is always a probability measure.

I checked the other results for the same flaw. Theorems 1, 2 and A.1(1) use `ProbApproxDP`, and the remaining privacy statements concern concrete `PMF`s or Gaussian measures, or are general lemmas.

## 5. P1: major gaps

### P1-1. The header has no scope statement, and most of the appendix is missing (L17-25)

The header says the module "formalizes the core mathematical results". It lists no theorems, no omissions and no deviations. The other paper files I looked at have a detailed results list, a scope section, or both.

The paper's abstract advertises four companion results. Only the fourth is present, and only in part. Not formalized:

- Theorem A.2 (flippancy truncation with a binary tree).
- Theorem A.3 and Corollary A.4 (simultaneous tail-flippancy analysis, an advertised contribution).
- Theorem A.5 (item-level `Ω(T^{1/3})` lower bound) and Remark A.6.
- Theorem B.1 (`K`-phase barrier) and Remark B.2 (online execution without advance knowledge).
- Theorem C.1 (quantitative exponent map and `r`-bucket transfer) and Theorem C.2 (one-item sufficient condition).
- Theorem D.1(3) (non-additive escape on the toy family), and Remarks D.3 and D.4.
- Lemma 1(4) (advanced composition) in the paper's form.

**Fix.** Add a results list and a "Not formalized" section covering these items and the P1-2 and P2 deviations. Also say that `lakefile.toml` and root-import wiring is deferred until all 17 papers finish. The file does not mention that either.

### P1-2. Strict-mode Theorem 2 asks for privacy on non-strict streams too (L461-481)

With `strictOnly = true`, accuracy is restricted to strict streams, but `ProbApproxDP M EventAddRemoveAdj` ranges over all streams. The paper fixes the strict model, so privacy there concerns neighbouring strict streams only.

The two conditions differ. Probe B gives a mechanism with identical output on every strict stream, so perfectly private in the paper's model, that fails the Lean clause for every `ε` and every `δ < 1`. A strict-model oracle from the paper therefore cannot be plugged into `theorem2_core_equivalence true`.

**The theorem is still right in substance.** On paper, the two versions of the predicate are equivalent with the same `c`:

1. Filter the input online by dropping any deletion that would make a count negative. Strict streams are unchanged.
2. Neighbouring streams then map to strict streams joined by at most two add/remove steps through strict streams. I checked this exhaustively for two items and `T ≤ 6` (89,844 pairs, 0 failures).
3. So a strict-only mechanism becomes `(2ε, (1+e^ε)δ)`-DP on all streams. Running it at `ε/2` and `d + 2` absorbs the loss.

This argument is not in the file, in the paper or in Lean.

**Fix.** Preferably use `fun x y => EventAddRemoveAdj x y ∧ ValidStream strictOnly x ∧ ValidStream strictOnly y` in both predicates. `handoffStream_strict` already supplies what the reduction needs. Otherwise prove the filter lemma, or disclose the difference.

## 6. P2: minor

1. **The constant may depend on the universe (L464-466).** `C` is chosen after `U`, while the paper's `O_{ε,d,β}` is uniform. This is harmless: I proved in Lean that one `C` works for every `U : Type` (probe C, `uniform_C`). State the uniform form or add that lemma.
2. **Only add/remove adjacency is covered.** The paper's proofs of Theorems 1, 2 and A.1 also claim replacement. The file has the two-step chain lemma (L474) but never applies it. Probe C does so, giving `(2ε, (1+e^ε)δ)` under replacement.
3. **Theorem 1's mechanism is offline.** `twoPhaseMech` reads the whole public stream in advance. The theorem statement allows this, but the docstring should say so, since Remark B.2 (the online version) is missing.
4. **Theorem D.1(1) is partly stated.** The "variance" theorem gives `E[g(Z)²]`. That equals the variance only through the separate unbiasedness theorem. The `Θ((1-q)^{-3})` and limit claims are absent.
5. **`ItemAddRemoveAdj` is broader than its description.** It lets one stream keep `u*` at some steps and the other keep it at others. That strengthens the upper bounds, but a future lower bound could not use it as the paper's relation.
6. **The gate overstates itself.** It reports skipped names as checked, its skip is by name suffix, and it does not test `isPartial`. A `sorry` named `*.ctorIdx._impl` passes. The "Exhaustive `#print axioms`" heading (L9613) covers 30 of 937 declarations.
7. **Unused definitions.** `flippancy` and `totalFlippancy` exist only for their own bounds. They belong to the missing Theorems A.2 and A.3.
8. **Cleanup.** Replace `ring` with `ring_nf` at L8933 and L9476. Remove the "Wait: …" working notes at L4197-4198. Tone down the exclamation marks in docstrings. Note that A.1's additive `+1` and `+2` are absorbed into the paper's `O(·)` for `T ≥ 2` and `ε ≤ 1`, but not for `T = 1` or large `ε` in part (2).

## 7. Required before acceptance

1. Change `PureDP` to `ProbPureDP` in `theoremA1_checkpoint_pureDP` (P0-1).
2. Add the results list and "Not formalized" section to the header (P1-1).
3. Restrict strict-mode privacy to valid streams, or bridge or disclose the difference (P1-2).

## 8. Probes and limits

All probes compile with exit 0, and the named theorems use only the three standard axioms. Run one with `bash /tmp/p08/run.sh /tmp/p08/<file>`.

| File | Content |
|---|---|
| `/tmp/p08/ProbeA.lean` | Zero measure proves A.1(2); the guarded form excludes it; `checkpointPureMech` is a probability measure |
| `/tmp/p08/ProbeB.lean` | `¬ CoreAdmitsPolySavings b mode 1`; clairvoyant mechanism rejected; strict-mode counterexample |
| `/tmp/p08/ProbeC.lean` | Uniform constant for Theorem 2; replacement adjacency |
| `/tmp/p08/ProbeD.lean` | Handoff witness; parity hypothesis satisfiable; item adjacency; Theorem 1 log factors |
| `/tmp/p08/Sweep.lean`, `/tmp/p08/G_*.lean` | Independent axiom sweep; gate tamper tests |
| `/tmp/p08/filter.py` | Exhaustive check of the strict filter |

I read the definitions and the statements of the main theorems, and the proofs of Theorem 2's assembly and privacy steps. For other proof scripts I relied on the kernel. No `.lean`, `lakefile.toml` or `lean-toolchain` file was modified.
