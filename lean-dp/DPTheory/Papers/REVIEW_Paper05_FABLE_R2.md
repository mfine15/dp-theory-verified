# Round-2 audit: `Paper05_ProperPureDP.lean`

Checked against `REVIEW_Paper05_FABLE.md` (Round 1) and `sources/prob05_book.tex`.
Lean 4.37.0, Mathlib v4.37.0. File audited: SHA-256 `7dacb6d1…cc1d600b`, 3512 lines. I modified no `.lean` file and not the Round-1 report; all experiments ran in a scratch copy.

## Verdict: **ACCEPT**

- **All five P1 findings are fixed**, in the theorem statements and not only in the text.
- **Six of the eight P2 findings are fixed and one is fixed in substance. One is still open: P2-1.** `lake build` still does not check this file. That is a build-configuration gap outside the file and does not affect any theorem.
- **No regressions.** No theorem was removed or given a new hypothesis. One bound has slightly worse constants for small classes, but only where it says nothing anyway (§3).
- **The acceptance covers** Lemma 3.1 to Proposition 3.5 of the paper except Theorem 3.4(3), plus the `α < 1/4` part of Appendix A. The packing bounds and floors have weaker lower-order terms than the paper's, and the header now says so. It is not a formalization of the whole paper.

| Severity | Round 1 | Fixed | Open | New in Round 2 |
|---|---|---|---|---|
| P0 | 0 | – | 0 | 0 |
| P1 | 5 | 5 | 0 | 0 |
| P2 | 8 | 7 (P2-2 in substance) | 1 (P2-1) | 3 small text or cleanup items |

---

## 1. Kernel and trust base: PASS

| Check | Result |
|---|---|
| `lake env lean DPTheory/Papers/Paper05_ProperPureDP.lean` | exit 0, run twice; 0 errors, 0 warnings, 0 `sorry` |
| Grep for `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `partial`, `opaque`, `set_option`, `macro`, `elab`, `notation` | No use in code; the only hits are `#print axioms` and the gate's own messages |
| In-file gate | PASSED, 229 declarations |
| My own sweep of the compiled module | 229 constants, 189 of them theorems; 0 disallowed axioms, 0 axioms, 0 opaques; all 99 non-private source declarations present |
| `#print axioms` | All 32 `theorem`s listed; each uses only `propext`, `Classical.choice`, `Quot.sound` |
| `leanchecker` on the compiled copy | exit 0 |
| `leanchecker` on a copy with the `module` keywords stripped, so that all proofs sit in the main `.olean` | exit 0 |

`leanchecker` replays this file's declarations and trusts its imports (Mathlib and `DPTheory`). I did not replay those.

---

## 2. Round-1 findings

### P1: all fixed

| # | Round-1 finding | Status | Evidence |
|---|---|---|---|
| P1-1 | `POINT ℕ` never shown improperly learnable | **Fixed** | `point_improper_pureDP_upper_bound_any` (3190) fixes `n₀(α,β,ε)` before the domain `X`, for every discrete `X`. `point_nat_separation` (3443) states both halves on `POINT ℕ`. I also instantiated the learner at `X = ℝ`. |
| P1-2 | Factor 2 loss in Theorem 3.2; `\|C\|` half missing | **Fixed** | `dual_vc_packing_bound` (891) now has coefficient 1 on `k'`. `dual_vc_packing_bound_class` (1392) is the missing half. The remaining logarithmic gap is disclosed in the header and both docstrings. |
| P1-3 | Unneeded `[MeasurableSingletonClass ↥H]` | **Fixed** | The hypothesis is gone from `countable_hypothesis_impossible` (2202) and is now proved by `measurableSingletonClass_of_countable` (2172). `[Nonempty X]` was dropped too. It instantiates at `X = ℝ` with any countable `H`. |
| P1-4 | Wrong theorem numbers | **Fixed** | I checked every numbered reference in the file against the paper's counters. 3.1 to 3.7, 2.1, A.1 and A.2 are all correct. |
| P1-5 | No statement of scope or deviations | **Fixed** | "Scope and Deviations" block at lines 55-81. The formulas quoted there match the theorem statements and the paper. One small omission: N-2. |

**P1-2 in detail.** With `k' = ln(1/δ)`:

| | Round 1 | Now | Paper |
|---|---|---|---|
| `ln\|F\| ≤ d*·(…)` | `2k' + 4 ln 2 + 1` | `k' + ln(2k' + 4 ln 2 + 2) + ln 2 + 1` | `k' + 2 + 2 ln 2` |
| `ln\|C\| ≤ d·d*·(…)` | missing | `k' + ln(2k' + 4 ln 2 + 2) + ln 2 + 2` | `k' + 3 + 2 ln 2` |

The hypotheses of the new `|C|` theorem can be met: I proved that a suitable cover, `d` and `d*` exist for every nonempty class on `Fin 5`.

### P2: seven fixed, one open

| # | Round-1 finding | Status | Evidence |
|---|---|---|---|
| P2-1 | `lake build` never checks this file | **OPEN** | `lakefile.toml` and `DPTheory.lean` were last modified before the Round-1 report and still do not mention `Papers`. There is no `.olean` for this file in the build directory. The header does not disclose this. |
| P2-2 | Harden the axiom gate | **Fixed in substance** | The gate now rejects opaques and is the last command. Planted `sorry` (in a private theorem), `axiom`, `native_decide`, `opaque` and `partial def` were all caught. `@[implemented_by]` on ordinary definitions still passes, as does anything added after the gate. Neither occurs here, and `implemented_by` alone cannot affect a kernel proof. |
| P2-3 | Meaning of the accuracy integral | **Fixed** | `lintegral_sampleMeasure_of_measurableSingleton` (276) and a docstring note. |
| P2-4 | Sample size linear in `\|C\|` | **Fixed** | `finite_admits_proper_pureDP` (2731) now states `n = ⌈ln(\|C\|/β) / (α(1 - e^{-ε/2}))⌉`, with a new proof. `β < 1` is no longer needed. |
| P2-5 | Rate missing from the separation | **Fixed** | `proper_vs_improper_separation` (3394) now includes `ln N - ln(1/(1-β)) ≤ n·ε` for every `N ≥ 1`. |
| P2-6 | Finitely supported `D` only | **Fixed** | Disclosed in the docstring of `IsPureDPPACLearner`. |
| P2-7 | Expose cover-level finiteness | **Fixed** | `IsFracCover.finite` (2006) and `universal_double_log_floor_cover_set` (2087). |
| P2-8 | Small items | **Fixed** | Sharp `\|C\|` floor for `α < 1/4` (1903), `[Nonempty X]` dropped from the dichotomy, two `#print axioms` lines added, sign-convention note added. |

---

## 3. Regression check

I compared every declaration with the Round-1 reviewer's scratch copy of the old file, which has the gate section removed.

- **Declarations:** 87 before, 107 now. The only one removed is `hash_collision_sum`, a helper replaced by the general `hashMeasure_collision`.
- **Core definitions:** `FinDist`, `trueErr`, `errorBall`, `sampleMeasure`, `IsPureDPPACLearner`, `IsProperPureDPPACLearner`, `IsFracCover`, `DualShatters`, `PrimalShatters` and `POINT` are unchanged. No result was made easier by weakening a definition.
- **Hypotheses:** none added to an existing theorem; several removed.
- **Packing bound and domain floors:** I proved in Lean that the new bounds are at least as strong as the old ones for all `k' ≥ 0` and `L ≥ 0`.
- **`|C|` floor:** the new bound is stronger once `L = ln ln|C|` exceeds about 1.72, and slightly weaker below that. This loses nothing. At the values I checked (`α` = 0.01, 0.1, 0.25, 0.4), neither version gives a positive bound until `L` is at least 4.4.

**Distance from the paper's floors (numerical).** The extra loss is at most about 0.133 for `|C|` (near `L ≈ 4.9`) and 0.114 for the domain version (near `L ≈ 6`). It tends to 0, so the header's "up to `o(1)`" is correct. The constant `C̃_α` matches the paper exactly.

**Instantiations I compiled**
- The dichotomy at `X = ℝ` (discrete σ-algebra) and at `X = Empty`, the case newly allowed.
- `point_nat_separation` at `ε = 1, α = β = 1/4`.

---

## 4. Remaining items (all optional, none blocks acceptance)

**P2-1 (carried over). Put the file in the build.** Until then, a change to `DPTheory` can break it without anyone noticing. Add a library that covers `DPTheory.Papers.+` to `lakefile.toml` and to `defaultTargets`. I have not tested such a configuration.

**N-1. "Optimal" is not justified.** Lines 45 and 2726-2730.
The header says "achieving the optimal `⌈…⌉` rate" and the docstring says "the paper's optimal logarithmic dependence on `|C|`". The paper claims only an `O(·)` upper bound. Its Theorem 3.7(1) gives classes that need only `Θ(log log N)` proper samples, so `ln|C|` is not optimal class by class. The file proves no matching lower bound in `α` or `β` either.
Fix: write "the paper's `O((ln|C| + ln(1/β))/(αε))` rate" instead.

**N-2. Three small omissions from the "Not formalized" list.** Lines 57-66.
- Corollary A.2(1) for `α ≥ 1/4`. Item 4 of the header implies this, but the list names only A.2(2).
- The exact value `ln Cov = ln 2` for `|C| = 2` in Theorem 3.4(1).
- The excluded case `d* = 0` in Theorem 3.2.

**N-3. Redundant hypotheses.** Harmless; I compiled proofs that the first two can go.
- `δ ≤ 1` in `IsFracCover.finite`: apply the theorem with `min δ 1`.
- `[Nonempty X]` in `universal_double_log_floor_pureDP`: it follows from `3 ≤ |C|`.
- `[Nonempty X]` in `pureDP_dual_vc_bound`: dual shattering already supplies a point (not compiled).
