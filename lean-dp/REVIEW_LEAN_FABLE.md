# Hostile audit of `DPTheory` (Lean 4.37.0, Mathlib v4.37.0)

Scope: `DPTheory/{Defs,Composition,Mechanisms,Information,Audit}.lean`, `DPTheory.lean`, and a readiness check against `sources/*.tex`. No `.lean`, `lakefile.toml` or `lean-toolchain` file was changed (SHA-256 checked before and after). All experiments ran in a scratch copy.

## Verdict: **MINOR REVISION**

- **Every theorem in the library is true as stated and kernel-checked.** I found no false, circular or vacuous theorem.
- **One definition is wrong at an edge and should be fixed before anyone builds on it (P0-1).** `RDP M Adj r ε` holds for *every* mechanism when `r ≤ 1`. No current theorem exploits this, and the fix is small. I compiled it and the whole stack still builds.
- **The library is sound but is not yet enough for the five papers.** The largest gaps are pairwise and variable-size privacy statements, finite-divergence hypotheses that are too strong, and measure-theoretic χ²/TV tools. Paper 4's main packing theorem does not involve DP at all, so `packing_lower_bound_*` does not help with it.

| Severity | Count | Blocks formalizing the papers? |
|---|---|---|
| P0 | 1 | Yes, fix first |
| P1 | 8 | Yes, for the paper named in each item |
| P2 | 8 | No |

---

## 1. Kernel and trust base: PASS

| Check | Result |
|---|---|
| `lake build` in place | OK, 6703 jobs (from cache) |
| Rebuild of all `DPTheory` modules from source, scratch copy | OK (Mathlib itself was not rebuilt) |
| `lake env lean DPTheory/Audit.lean` | exit 0; all 83 entries report only `[propext, Classical.choice, Quot.sound]` |
| Grep for `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `partial` | No hits except the word "axioms" in `Audit.lean`'s docstring and its `#print axioms` lines. Also no `opaque`, `macro`, `elab`, `notation`, `csimp` or `set_option` |
| `collectAxioms` over **all 251** constants in the `DPTheory` modules, including private and auto-generated ones | 0 use any other axiom; 0 are axioms, unsafe or partial |
| `leanchecker` replay of the four modules | exit 0 for each |
| Second kernel: `nanoda_bin` on an export of the 83 audited theorems and their dependencies | 50,288 declarations, no type-checker errors (one pretty-printer message, "Unable to print axioms", which is not a checking failure) |

**Audit coverage.** All 82 declarations written with the keyword `theorem` are in `Audit.lean`, plus the lemma `renyiDiv_self`. About 30 public `lemma`s are **not** listed, so "every exported theorem" is not literally met (see P2-1). My 251-constant sweep covers them, and they are clean.

---

## 2. P0: definition bug

### P0-1. `RDP` is true for every mechanism when `r ≤ 1`
`DPTheory/Defs.lean:577-583` (`renyiDiv`) and `DPTheory/Defs.lean:682-683` (`RDP`)

`renyiDiv r μ ν` returns the dummy value `0` when `r ≤ 1`. Its docstring says so. `RDP` takes any `r : ℝ`, does not require `1 < r`, and its docstring gives no warning. This compiles:

```lean
theorem probe_rdp_vacuous (M : α → Measure β) (Adj : α → α → Prop) {r : ℝ} (hr : r ≤ 1) (ε : ℝ) :
    RDP M Adj r ε := by
  intro x y _; simp [renyiDiv, not_lt.mpr hr]
```

So publishing the raw data is "(1, 0)-RDP". The true order-1 value is the KL divergence, which is `∞` there. `0` is the most dangerous possible dummy for a divergence, because it certifies perfect privacy.

**What is not affected:** `ZCDP` quantifies over `1 < r` and is correct. I checked that a deterministic non-constant mechanism fails `ZCDP` for every `ρ`. `RDP.mono` and `zcdp_iff_forall_rdp` are true as stated.

**Fix (compiled; the full stack still builds):**

```lean
def RDP (M : α → Measure β) (Adj : α → α → Prop) (r ε : ℝ) : Prop :=
  1 < r ∧ ∀ x y, Adj x y → renyiDiv r (M x) (M y) ≤ ENNReal.ofReal ε

-- zcdp_iff_forall_rdp
  · intro h r hr; exact ⟨hr, fun x y hxy => h x y hxy r hr⟩
  · intro h x y hxy r hr; exact (h r hr).2 x y hxy

-- RDP.mono (Composition.lean:63)
  ⟨h.1, fun x y hxy => (h.2 x y hxy).trans (ENNReal.ofReal_le_ofReal hε)⟩
```

Optional improvement: make `renyiDiv 1 μ ν = klDiv μ ν` and require `1 ≤ r`.

---

## 3. P1: hypotheses, edge cases and API gaps

### P1-1. Finite divergences demand `q ω > 0` everywhere, and silently give wrong values without it
`DPTheory/Information.lean:620-633`, and hypothesis `hq_pos` at lines 646, 661, 670, 698, 741, 845, 870

- `klDivFin` uses real division and `Real.log 0 = 0`. For `p = (1,0)`, `q = (0,1)` Lean gives **`klDivFin = 0`, `chiSqFin = 1`, `tvFin = 1`** (checked). The true KL and χ² are `∞`.
- The theorems are protected by `hq_pos`, so none is false. Finite Pinsker *would* be false with only `0 ≤ q` (checked).
- That guard is too strong. The theorems cannot be applied even to `p = q = (1,0)`. Any distribution with a zero atom is excluded.

**Fix:** replace `hq_pos` with `(hq : ∀ ω, 0 ≤ q ω) (hac : ∀ ω, q ω = 0 → p ω = 0)`. I proved the key identity and Gibbs' inequality in this form (Appendix A); I did not redo the others. For `tvFin_sq_le_quarter_chiSqFin`, `hac` is needed as well. Also state the junk values in the docstrings.

**Other edge cases here are fine:** an empty `Ω` contradicts `∑ p = 1`, so those theorems are then trivially true. `hellingerSqFin_le_tvFin` correctly needs no normalization. `p ω = 0` is handled correctly.

### P1-2. Finite and measure-theoretic divergences are not connected
`DPTheory/Information.lean:186-190` and `617-633`

Nothing relates `klDivFin` to `klDiv`, or `tvFin` to `tvProb`. There is no χ² or Hellinger divergence for measures. Papers 15 and 16 work on standard Borel output spaces, where the `Fin` results do not apply.

**Add:** `klDiv p.toMeasure q.toMeasure = ENNReal.ofReal (klDivFin …)` under absolute continuity; the analogous `tvProb` identity; a `chiSqDiv : Measure β → Measure β → ℝ≥0∞` that is `⊤` when `¬ μ ≪ ν`; and `klDiv ≤ chiSqDiv`.

### P1-3. No pairwise `(ε, δ)`-closeness predicate, and only fixed-size datasets
`DPTheory/Defs.lean:67-69, 171-179`

`ApproxDP` is defined for a mechanism and an adjacency relation on *one* dataset type. The pairwise form appears only inside hypotheses (`Defs.lean:288, 466`). `HammingAdj` is substitution on `Fin n → X`.

Paper 4's structural exponential mechanism (`prob04_book.tex:498`) goes `S → S₀ → S'`, where `S₀` has `n − 1` records, with *different* parameters on each step. `group_privacy` cannot express that.

**Add:** `def DPClose (μ ν : Measure β) (ε δ : ℝ)` with `trans`, `map`, `bind`, `prod`; restate `ApproxDP` through it; and add an add/remove adjacency on `Multiset` or `List`. The transitivity step is proved in Appendix A (`close_trans`).

### P1-4. Packing lemmas are correct but do not match Papers 4 and 5
`DPTheory/Information.lean:61-176`

The statements check out: the constants are right (`|ι|(1−β) ≤ e^{kε}`, and `|ι|(1−β−δ_k) ≤ e^{kε}` with `δ_k = (∑_{j<k} e^{jε})δ`), the signs are right, and only `M x₀` must be a probability measure. The mismatch is in use:

- **Paper 4, Theorem 1a (`prob04_book.tex:150`) is not a DP theorem.** It is proved with Haussler's packing lemma and by peeling densities. No `DPTheory` packing lemma applies. I found no Haussler lemma in this Mathlib.
- **Paper 5 (`prob05_book.tex:144, 269, 282`) needs a bound for one event averaged over a random sample**, `μ(B) ≥ e^{-εn} · Pr_{S,A}[A(S) ∈ B]`, where the error balls overlap. The library requires fixed datasets and disjoint events.

**Add:** `PureDP.event_lower_bound` and `PureDP.event_lower_bound_avg`, both proved in Appendix A. A version with bounded overlap (`∑ᵢ 1_{Eᵢ} ≤ L`) would cover fractional packings.

### P1-5. The pure-DP → KL bound is only linear, and the density bound is hidden
`DPTheory/Information.lean:526-609`

`klDiv ≤ ε` is correct. For a one-directional `Adj` it is also the best possible. With symmetric adjacency the sharp bound is `ε(e^ε−1)/(e^ε+1) ≤ ε²/2`, and a lower bound that uses `ε` instead loses a factor of about `1/ε`.

Paper 16 needs the density in `[e^{-ε}, e^ε]` and the rate `e^{-ε}(e^ε−1)²` (`prob16_book.tex:250-264, 309-327`). The fact `dM(x)/dM(y) ≤ e^ε` a.e. is proved inline at lines 541-557 and cannot be reused.

**Add:** export `PureDP.rnDeriv_le` (proved in Appendix A), its symmetric lower bound, the Bhatia–Davis variance bound, and the symmetric KL bound.

### P1-6. Docstrings claim results that do not exist
| Location | Claim | Reality |
|---|---|---|
| `Composition.lean:32-33` | Parallel composition for both 2-block `Measure.prod` and `Measure.pi`, "for both `PureDP` and `ApproxDP`" | **No `ApproxDP.parallel_prod`.** Proved in Appendix A |
| `Composition.lean:22` | Post-processing for `PMF.bind` / `PMF.map` | Only `PMF.bind` is present |
| `Defs.lean:25` | `lintegral_le_of_approxDP`, `integral_le_of_approxDP` | Neither name exists. Actual names: `lintegral_le_of_measure_le_mul_add`, `integral_le_of_approxDP_pair` |
| `Information.lean:21` | Datasets "within `k` adjacent steps" | The hypothesis is a chain of **exactly** `k` steps. These agree only if `Adj` is reflexive (via `AdjChain.mono`) or `ε ≥ 0` is used separately |
| `Mechanisms.lean:853-858` | `gaussianMech_zcdp_exact` | Proves sufficiency of `v = Δ²/(2ρ)`, not necessity. Necessity is true and proved in Appendix A (`gaussianMech_zcdp_tight`) |

### P1-7. Exponential mechanism cannot express Paper 4's mechanism
`DPTheory/Mechanisms.lean:365-397`

The output space is one fixed `Fintype Ω` and every weight is strictly positive. Paper 4 samples from a **data-dependent** candidate set `K(S)` with an added rank penalty (`prob04_book.tex:471-520`) and gets `(ε, δ)`-DP. Outputs outside `K(S)` need weight zero.

**Add:** a `weightedPMF` from a finitely supported weight `w : α → Ω → ℝ≥0∞` with `0 < ∑ w < ∞`, plus the criterion `Z_new ≤ δ/(e^ε+1) · Z_surv → ApproxDP`. Paper 5's finite-class use (`prob05_book.tex:269`) is already covered.

### P1-8. Noise and composition tools missing for Papers 15–17
- **Discrete Laplace** (`Mechanisms.lean:577-712`): privacy only. Paper 17 (`prob17_book.tex:736-755`) needs the tail `Pr[|Z| > t] = 2r^{t+1}/(1+r)`, the variance `2r/(1−r)²`, symmetry, and independent noise on vectors under ℓ₁ sensitivity. There is no continuous Laplace mechanism, and I found none in Mathlib's `Probability` directory.
- **Composition** (`Composition.lean:304-518`): two steps only. Paper 16 needs `k` rounds that depend on the history. The PMF API has the joint transcript only for `PureDP` (line 458) and only the marginal for `ApproxDP` (line 495); add `ApproxDP.adaptive_pmf_joint`.
- **TV and KL** (Papers 15, 16): no TV data processing, no subadditivity over products, no mixture convexity, no KL tensorization over `Measure.pi`. Mathlib already has `klDiv_compProd_eq_add` and `klDiv_map_le`, which are good starting points.

---

## 4. P2: polish

1. **`Audit.lean` cannot fail.** It prints axioms but asserts nothing, and `lake build` does not compile it because `DPTheory.lean` does not import it. Use `#guard_msgs`, or a `run_cmd` that loops over every `DPTheory` constant and throws on a non-standard axiom, and add it as a build target.
2. **Negative `δ` is treated as `0`** (`Defs.lean:171-173`). Checked: for `δ ≤ 0`, `ApproxDP M Adj ε δ ↔ PureDP M Adj ε`. `RDP` and `ZCDP` clamp negative parameters the same way. Theorems that need `0 ≤ δ` do assume it, and they need to. Document it.
3. **The definitions accept non-probability measures.** The zero measure is `ε`-DP for every `ε`, even negative. `tradeoffFn P (⊤ • Q) t = 1` for `t ≥ 0`, so `FDP` can be meaningless for infinite measures (both checked). The main theorems assume probability measures where it matters. Add a docstring warning or a bundled mechanism structure.
4. **Rényi API is thin.** There is no data processing for `renyiDiv`, no RDP/zCDP composition or post-processing, and no `PureDP → ZCDP → ApproxDP` conversion. Without the last, the Gaussian result cannot yield an `(ε, δ)` guarantee. The Gaussian is also scalar-only, while Paper 15's comparison (`prob15_book.tex:308`) uses `N(0, σ² I_d)`.
5. **`FDP` post-processing** covers deterministic maps only. Add the Markov-kernel version.
6. **`Δ = 0` is excluded** in `expMechPMF_pureDP` and `discLapMech`, and `discLapMech` carries proofs as arguments, which makes rewriting awkward.
7. **Unused hypothesis** `_hε` in `klDiv_le_of_pureDP` (`Information.lean:527`). Remove it.
8. **`le_cam_two_point`** covers deterministic tests only. Add `[0,1]`-valued tests; `tradeoffFn` already uses them.

---

## 5. What I tried to break and could not

**`Defs.lean`**
- `ApproxDP` / `PureDP`: standard, over all measurable events. With probability measures, `ε < 0` is correctly unsatisfiable on any adjacent pair (checked). For non-symmetric `Adj` the guarantee is one-directional, as expected.
- `tradeoffFn P Q t` is exactly Dong–Roth–Su's `T(P,Q)(α)`: `t` is the **Type I error**, not `1 −` it; the value is the Type II error `1 − ∫φ dQ`; and `φ` ranges over all measurable `[0,1]`-valued tests.
- `approxDP_iff_fdp` is a real two-way result: the forward direction uses layer-cake integration, the reverse uses indicator tests. `FDP` uses `T(M y, M x)`, which matches the direction of `ApproxDP` for non-symmetric `Adj`. `approxDP_iff_sym_fdp` gives the standard symmetric `f_{ε,δ}` and properly assumes symmetry.
- `renyiDiv` **does** return `⊤` when `μ` is not absolutely continuous with respect to `ν`, for `r > 1`. The classic `rnDeriv` bug is absent. The PMF version handles `0/0` correctly.

**`Composition.lean`**
- Adaptive composition is genuinely adaptive: the second kernel takes both the dataset and the first output. Privacy of the second stage is required for every fixed `b`, which is the standard hypothesis.
- **`δ₁ + δ₂` is right; no `e^{ε₁}δ₂` term is lost.** The proof bounds `f_x ≤ min(f_x, e^{ε₂}f_y) + δ₂` and integrates `δ₂` against `M₁ x`, which has mass 1, *before* changing measure. The truncated function is at most 1, so the first stage costs exactly `δ₁`.
- Group privacy gives the standard `δ · ∑_{j<k} e^{jε}`, and the closed form correctly excludes `ε = 0`.
- `parallel_pi` is not vacuous. Its assumption that at most one block changes is essential. Note that partitioning *by record value* under substitution adjacency can change **two** blocks, so it does not qualify.

**`Mechanisms.lean`**
- Randomized response: normalization, privacy, tightness, unbiasedness and both variance formulas re-derived by hand and correct, including `k = 1`.
- Exponential mechanism: `ε/(2Δ)` in general and `ε/Δ` for monotone scores are right, the partition function is positive, and the tail bound is the standard one.
- Discrete Laplace: the normalizer `(1−r)/(1+r)` is right, and privacy holds for every integer `Δ > 0`.
- Gaussian: Mathlib's `v` is the **variance**. Absolute continuity is proved, not assumed. The value `r(μ₁−μ₂)²/(2v)` comes from completing the square. `v = 0` is excluded.
- The negative results cover every real `ε` and every `δ < 1`.

**`Information.lean`**
- `tvProb` correctly halves Mathlib's `[0,2]`-valued `tvDist`. Pinsker (`2·TV² ≤ KL`, in nats) holds without assuming finite KL. Le Cam has the correct error events.
- Finite constants are right: `2H² ≤ KL`, `H² ≤ TV`, `TV² ≤ 2H²`, `TV² ≤ χ²/4`, with `H²` including the factor `1/2`.

---

## 6. Readiness by paper

| Paper | Usable now | Missing from `DPTheory` | Outside its scope |
|---|---|---|---|
| **4** Distributional packing | `boltzmannPMF`, post-processing | P1-3, P1-7 (matroid appendix only) | Haussler's lemma, disagreement overlap, matroid closure |
| **5** Proper vs. improper | `group_privacy_hamming`, `expMechPMF` | P1-4 | Haussler, minimax/LP duality, Parseval on the cube |
| **15** Shuffle DP | `ApproxDP` with `HammingAdj`, post-processing, Pinsker | P1-2, P1-8; hockey-stick form `∫(p − e^ε q)₊ ≤ δ` | Multiset/shuffler measurability, level-1 inequality |
| **16** Interactive LDP | `PureDP` with `Adj := fun _ _ => True`, Pinsker | P1-2, P1-5, P1-8 (`k` rounds) | Walsh analysis, conditional independence of transcripts |
| **17** Two-party DP | `discLapMech_pureDP`, `prod_comp` | P1-8 (tails, variance, vector noise) | Computational DP and PPT adversaries, McDiarmid |

**Suggested order:** P0-1 → P1-6 → P1-3 → P1-1 and P1-2 → P1-4 and P1-5 → P1-7 and P1-8 as each paper starts.

---

## Appendix A. Verified glue lemmas

These compile against the current library, and `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for each theorem.

```lean
import DPTheory
open MeasureTheory ProbabilityTheory InformationTheory Set DPTheory
open scoped ENNReal NNReal

section fin
variable {Ω : Type*} [Fintype Ω]
lemma klDivFin_eq_sum_klFun_of_ac {p q : Ω → ℝ} (hp_sum : ∑ ω, p ω = 1) (hq_sum : ∑ ω, q ω = 1)
    (hac : ∀ ω, q ω = 0 → p ω = 0) : klDivFin p q = ∑ ω, q ω * klFun (p ω / q ω) := by
  have h1 : ∀ ω, q ω * klFun (p ω / q ω) = p ω * Real.log (p ω / q ω) + (q ω - p ω) := by
    intro ω
    by_cases hq : q ω = 0
    · simp [hq, hac ω hq]
    · unfold klFun; field_simp; ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, hq_sum, hp_sum, sub_self, add_zero]
  rfl

theorem klDivFin_nonneg_of_ac {p q : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω, p ω = 1)
    (hq : ∀ ω, 0 ≤ q ω) (hq_sum : ∑ ω, q ω = 1) (hac : ∀ ω, q ω = 0 → p ω = 0) :
    0 ≤ klDivFin p q := by
  rw [klDivFin_eq_sum_klFun_of_ac hp_sum hq_sum hac]
  exact Finset.sum_nonneg fun ω _ => mul_nonneg (hq ω) (klFun_nonneg (div_nonneg (hp ω) (hq ω)))
end fin

section dp
variable {α β : Type*} [MeasurableSpace β]

/-- Single-event lower bound used by Papers 4/5 (`μ(B) ≥ e^{-εn} Pr[A(S) ∈ B]`). -/
theorem PureDP.event_lower_bound {n : ℕ} {X : Type*} [DecidableEq X] {M : (Fin n → X) → Measure β}
    {ε : ℝ} (hM : PureDP M HammingAdj ε) (x x₀ : Fin n → X) {s : Set β} (hs : MeasurableSet s) :
    M x s ≤ ENNReal.ofReal (Real.exp (n * ε)) * M x₀ s :=
  hM.group_privacy_hamming n x x₀ (by simpa [HammingDist] using hammingDist_le_card_fintype (x := x) (y := x₀)) s hs

/-- Its average over a random dataset `S ∼ ρ`. -/
theorem PureDP.event_lower_bound_avg {n : ℕ} {X : Type*} [DecidableEq X]
    [MeasurableSpace (Fin n → X)] {M : (Fin n → X) → Measure β}
    {ε : ℝ} (hM : PureDP M HammingAdj ε) (ρ : Measure (Fin n → X)) [IsProbabilityMeasure ρ]
    (x₀ : Fin n → X) {s : Set β} (hs : MeasurableSet s) :
    ∫⁻ x, M x s ∂ρ ≤ ENNReal.ofReal (Real.exp (n * ε)) * M x₀ s :=
  (lintegral_mono fun x => PureDP.event_lower_bound hM x x₀ hs).trans (by simp)

/-- Missing 2-block parallel composition for `ApproxDP` (claimed by the module docstring). -/
theorem ApproxDP.parallel_prod {α α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace β₁] [MeasurableSpace β₂]
    {Adj : α → α → Prop} {Adj₁ : α₁ → α₁ → Prop} {Adj₂ : α₂ → α₂ → Prop}
    (proj₁ : α → α₁) (proj₂ : α → α₂)
    (hpart : ∀ x y, Adj x y → (Adj₁ (proj₁ x) (proj₁ y) ∧ proj₂ x = proj₂ y) ∨
      (proj₁ x = proj₁ y ∧ Adj₂ (proj₂ x) (proj₂ y)))
    {M₁ : α₁ → Measure β₁} {M₂ : α₂ → Measure β₂}
    [∀ a, IsProbabilityMeasure (M₁ a)] [∀ a, IsProbabilityMeasure (M₂ a)] {ε δ : ℝ}
    (hM₁ : ApproxDP M₁ Adj₁ ε δ) (hM₂ : ApproxDP M₂ Adj₂ ε δ) :
    ApproxDP (fun x => (M₁ (proj₁ x)).prod (M₂ (proj₂ x))) Adj ε δ := by
  intro x y hxy S hS
  rcases hpart x y hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Measure.prod_apply hS, Measure.prod_apply hS, h2]
    exact lintegral_le_of_measure_le_mul_add ENNReal.ofReal_ne_top (hM₁ _ _ h1)
      (measurable_measure_prodMk_left hS) (fun _ => prob_le_one)
  · rw [Measure.prod_apply_symm hS, Measure.prod_apply_symm hS, h1]
    exact lintegral_le_of_measure_le_mul_add ENNReal.ofReal_ne_top (hM₂ _ _ h2)
      (measurable_measure_prodMk_right hS) (fun _ => prob_le_one)

/-- Heterogeneous (pairwise) composition through an intermediate law, as in Paper 4 Thm (sem)(a). -/
theorem close_trans {μ ν ξ : Measure β} {a b c d : ℝ≥0∞}
    (h₁ : ∀ s, MeasurableSet s → μ s ≤ a * ν s + b) (h₂ : ∀ s, MeasurableSet s → ν s ≤ c * ξ s + d) :
    ∀ s, MeasurableSet s → μ s ≤ (a * c) * ξ s + (a * d + b) := by
  intro s hs
  calc μ s ≤ a * (c * ξ s + d) + b := (h₁ s hs).trans (by gcongr; exact h₂ s hs)
    _ = _ := by ring

/-- True tightness for the Gaussian mechanism: `ρ ≥ Δ²/(2v)` is NECESSARY (only sufficiency is in the library). -/
theorem gaussianMech_zcdp_tight {α : Type*} {Adj : α → α → Prop} {q : α → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {ρ : ℝ} (h : ZCDP (gaussianMech q v) Adj ρ) (hρ : 0 ≤ ρ) {x y : α} (hxy : Adj x y) :
    (q x - q y) ^ 2 / (2 * v) ≤ ρ := by
  have h2 := h x y hxy 2 (by norm_num)
  unfold gaussianMech at h2
  rw [renyiDiv_gaussianReal (by norm_num) _ _ hv,
    ENNReal.ofReal_le_ofReal_iff (by positivity), mul_div_assoc] at h2
  linarith

/-- Pointwise density bound currently buried inside `klDiv_le_of_pureDP`. -/
theorem PureDP.rnDeriv_le {M : α → Measure β} [∀ x, IsProbabilityMeasure (M x)]
    {Adj : α → α → Prop} {ε : ℝ} (hM : PureDP M Adj ε) {x y : α} (hxy : Adj x y) :
    ∀ᵐ z ∂(M y), (M x).rnDeriv (M y) z ≤ ENNReal.ofReal (Real.exp ε) := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) fun s hs _ => ?_
  rw [setLIntegral_const]
  exact (Measure.setLIntegral_rnDeriv_le s).trans (hM x y hxy s hs)
end dp
```

## Appendix B. Edge-case probes

All compile.

```lean
import DPTheory
open MeasureTheory ProbabilityTheory Set DPTheory
open scoped ENNReal NNReal

/-! Edge-case probes -/
section
variable {α β : Type*} [MeasurableSpace β]

-- P1: RDP at order r ≤ 1 is vacuous for EVERY mechanism, with ε = 0
theorem probe_rdp_vacuous (M : α → Measure β) (Adj : α → α → Prop) {r : ℝ} (hr : r ≤ 1) (ε : ℝ) :
    RDP M Adj r ε := by
  intro x y _; simp [renyiDiv, not_lt.mpr hr]

-- P1: negative δ silently means δ = 0
theorem probe_neg_delta (M : α → Measure β) (Adj : α → α → Prop) (ε : ℝ) {δ : ℝ} (hδ : δ ≤ 0) :
    ApproxDP M Adj ε δ ↔ PureDP M Adj ε := by
  simp [ApproxDP, PureDP, ENNReal.ofReal_of_nonpos hδ]

-- zero "mechanism" is ε-DP for every ε, even negative
theorem probe_zero_mech (Adj : α → α → Prop) (ε : ℝ) : PureDP (fun _ : α => (0 : Measure β)) Adj ε := by
  intro x y _ s _; simp

-- negative ε is unsatisfiable for probability mechanisms on any adjacent pair
theorem probe_neg_eps {M : α → Measure β} [∀ x, IsProbabilityMeasure (M x)] {Adj : α → α → Prop}
    {ε : ℝ} (hε : ε < 0) {x y : α} (hxy : Adj x y) : ¬ PureDP M Adj ε := by
  intro h
  have := h x y hxy univ MeasurableSet.univ
  simp only [measure_univ, mul_one] at this
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)] at this
  linarith [Real.exp_lt_one_iff.mpr hε]

-- FDP junk for infinite measures: tradeoffFn P (⊤ • Q) ≡ 1 for t ≥ 0
theorem probe_tradeoff_junk (P Q : Measure β) {t : ℝ} (ht : 0 ≤ t) :
    tradeoffFn P ((⊤ : ℝ≥0∞) • Q) t = 1 := by
  unfold tradeoffFn
  have : {r : ℝ | ∃ φ : β → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      ∫ x, φ x ∂P ≤ t ∧ r = 1 - ∫ x, φ x ∂((⊤ : ℝ≥0∞) • Q)} = {1} := by
    ext r; constructor
    · rintro ⟨φ, _, _, _, rfl⟩; simp [integral_smul_measure]
    · rintro rfl
      exact ⟨fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, by simpa using ht, by simp⟩
  rw [this, csInf_singleton]

-- renyiDiv: r>1, non-ac gives ⊤ (good)
theorem probe_renyi_top {r : ℝ} (hr : 1 < r) {μ ν : Measure β} (h : ¬ μ ≪ ν) : renyiDiv r μ ν = ⊤ := by
  simp [renyiDiv, hr, h]

-- deterministic non-constant mech is not zCDP, but is (1,0)-RDP
theorem probe_det_not_zcdp [MeasurableSingletonClass β] {f : α → β} {Adj : α → α → Prop} {x y : α}
    (hxy : Adj x y) (hne : f x ≠ f y) (ρ : ℝ) : ¬ ZCDP (fun a => Measure.dirac (f a)) Adj ρ := by
  intro h
  have h2 := h x y hxy 2 (by norm_num)
  have hac : ¬ (Measure.dirac (f x) ≪ Measure.dirac (f y)) := by
    intro hac
    have := hac (s := {f x}) (by rw [Measure.dirac_apply' _ (measurableSet_singleton _)]; simp [hne.symm])
    simp at this
  simp only [probe_renyi_top (by norm_num : (1:ℝ) < 2) hac] at h2
  exact absurd (top_le_iff.mp h2) ENNReal.ofReal_ne_top
end

section fin
-- klDivFin junk: p=(1,0), q=(0,1) gives KL = 0 (true value ∞), χ² = 1 (true value ∞), TV = 1
noncomputable def pp : Fin 2 → ℝ := ![1, 0]
noncomputable def qq : Fin 2 → ℝ := ![0, 1]
theorem probe_kl_junk : klDivFin pp qq = 0 ∧ chiSqFin pp qq = 1 ∧ tvFin pp qq = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [klDivFin, chiSqFin, tvFin, pp, qq, Fin.sum_univ_two]; norm_num
-- hence finite Pinsker with only `0 ≤ q` would be FALSE
theorem probe_pinsker_needs_ac : ¬ (2 * (tvFin pp qq) ^ 2 ≤ klDivFin pp qq) := by
  obtain ⟨h1, _, h3⟩ := probe_kl_junk; rw [h1, h3]; norm_num
-- and the theorems as stated do not apply to the harmless pair p = q = (1,0)
theorem probe_hq_pos_fails : ¬ (∀ ω, 0 < pp ω) := fun h => by simpa [pp] using h 1
end fin
```
