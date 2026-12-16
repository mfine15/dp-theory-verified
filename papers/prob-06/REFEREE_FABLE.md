# Referee Report: Open Problem #6 (Efficient DP Learning of Margin-Free Halfspaces)

**Verdict: `MINOR REVISION`**

The core result is correct: Algorithm 1 is unconditionally ρ-zCDP, and the sample complexity
`O(d^2.5 √log d √log(1/δ) / (αε))` on `{0,1}^d` follows from the proof. I found no privacy or convergence error.

Theorem 2 as written does contain a **false runtime exponent** (`d^6.5` should be `d^7.5`) and a simplification that
needs an extra hypothesis. The stated improvement over Ene et al. is **arithmetically wrong**, two pieces of prior art
are missing, and `verify.py` does not test the regime the theorem covers. All of these can be fixed by local edits.

"Minor" refers to correctness. The contribution over Ene et al. (APPROX 2025) is **polylogarithmic only**, with the same
`d²√log(1/ρ₀)` rate, so I would not call it a "Major Partial" resolution.

---

## 1. Soundness table

| Statement | Status | Comment |
|---|---|---|
| Lemma 1 (Muroga–Hadamard roundness) | **Holds** | Vertex, Cramer and Hadamard steps, ball radius and constants all check. |
| Theorem 1 (unconditional ρ-zCDP) | **Holds** (real arithmetic) | Finite-precision noise is not covered; see M4. |
| Lemma 2 (primal–dual OGD certificate) | **Holds** | Deterministic identity plus telescoping. The constant is loose: `‖u¹−u‖² ≤ 1`, not 4. |
| Lemma 3 (volume growth ≥ 3/e^{1/4} > 2.336) | **Holds** (exact inner arithmetic) | Every constant re-derived. |
| Lemma 3, rounding of `B_r` | **Holds** | Errors do not accumulate; see §2.3. |
| `O(log(d/α))`-bit OGD and eigendecomposition | **Gap** (fixable) | Asserted but never proved; see M3. |
| Theorem 2.1 (LP violation bound) | **Holds** | |
| Theorem 2.2, sample complexity with the additive VC term | **Holds** | |
| Theorem 2.2, simplified form for `β ≥ e^{-d}` | **Missing hypothesis** | Drops `d log(1/α)/α`; see M2. |
| Theorem 2.2, runtime `Õ(d^6.5 …)` | **False** | Correct value is `Õ(d^7.5 …)`; see M1. |
| "Eliminates `log^1.5(1/δ)·log²(d/β)`" vs Ene et al. | **False as stated** | See M5. |
| Part A (conditional negative answer) | **Correct citation, not new** | Assumptions and the `log*` claim need care; see m1. |

---

## 2. Critical checks

### 2.1 Privacy: passes

**Does changing example `i` change `q̄_j` for `j ≠ i`?** No, under the correct conditioning. The noisy gradients `g̃^(s)`,
and hence all iterates `u^(s)`, are released outputs. zCDP adaptive composition bounds the privacy loss at each *fixed*
transcript prefix. Given that prefix, `q_j^(s) = 1[⟨u^(s), ã_j⟩ < γ]` is a function of `a_j` alone. Between neighbours,
example `i` shifts the *distribution* of `u^(s+1)`, and the `ρ_q` charged to Access 1 already pays for that.

I checked this with a coupled run of 400 steps on neighbouring inputs with a shared released transcript:
`max_{j≠i} |q̄_j − q̄'_j| = 0` exactly, and `n·Δg ≤ 2`.

| Access | Sensitivity | Noise | zCDP |
|---|---|---|---|
| OGD step (×K) | `2/n` | `σ_g² = 2K/(n²ρ_q)` | `ρ_q/K` each, `ρ_q` total |
| `C(ū)` | `1/n` | `1/(2n²ρ_q)` | `ρ_q` |
| `Z` | `1/n` | `1/(2n²ρ_q)` | `ρ_q` |
| `S_M` (Frobenius) | `2/n` | `2/(n²ρ_q)` | `ρ_q` |

- The total is `R · 4ρ_q = ρ`. Halting uses only privatized scalars, so stopping early never costs more.
- Dividing by `Z̃` is post-processing, and `Z̃ > α_emp/8 > 0` whenever it happens.
- Realizability is never used. Clipping to `[0,2]` gives `I ⪯ L_r ⪯ √17 I` on every input.
- The zCDP-to-(ε,δ) conversion is right, and `ρ ≥ ε²/(8 ln(1/δ))` does hold for all `δ < 1/2`, `ε ≤ 1`.

The design depends on `q̄` never being released and on the full iterate sequence being treated as public. The proof should
say the second point explicitly.

### 2.2 Convergence and sample complexity: passes

- **Key inequality.** For unit `u* ∈ K_r`, `0 < ⟨u*,ã_i⟩ ≤ 1`, so `u*ᵀMu* ≤ ⟨u*, p/Z⟩ < γ = 1/(32D)`.
- **Spectral error.** `1/(128D) + 1/(192D) = 5/(384D) < 1/(64D) = τ`.
- **Determinant.** `∏(1+8λ_j) ≥ 1 + 8 tr M = 9`, so `det L_r ≥ 3`.
- **Norm growth.** `‖L_r u*‖² < 1 + 1/(2D)`, so the `D`-th power is at most `e^{1/4}`. The ratio is `≥ 2.3364`.
- **Rounds.** Initial volume fraction `≥ ρ₀^D` gives `R = D ln(1/ρ₀)/ln 2.3 = O(d log(1/ρ₀))`. On the cube this is `O(d² log d)`.

Exponent count for the binding constraints (E2 and E5), with `ρ_q = ρ/(4R)`:

```
noise ~ √(R/ρ)·√D / n  ≤  c·α/D
n ≳ D^{3/2} · √R · √log(1/δ) / (αε)
  = D^{3/2} · √(D log(1/ρ₀)) · √log(1/δ) / (αε)
  = D² √log(1/ρ₀) √log(1/δ) / (αε)
  = d^{2.5} √log d √log(1/δ) / (αε)          [log(1/ρ₀) = Θ(d log d)]
```

The `√R` from splitting the zCDP budget is correctly included. E1 gives the same order, and E4 is never dominant.

### 2.3 Bit precision: the `B_r` claim passes, the low-precision claim has a gap

Rounding does **not** accumulate harmfully over the `R = O(d² log d)` rounds. `K_{r+1}` is defined from the *stored* `B_{r+1}`,
so each round loses only its own factor. With `σ_min(B_r) ≥ 17^{-r/2}/2 ≥ 2^{-3R}`, the relative error is `≤ 2^{-6R}` and the
per-round loss is `1 ± 2^{-5R}`. `P = 10R + 100D` is ample. Computing `B_rᵀa_i` at this precision is also safe, since
`‖B_rᵀa_i‖ ≥ σ_min(B_r)`.

---

## 3. Required corrections

**M1. Runtime exponent is wrong.** The stated `O(RKnd)` evaluates to

`d² · (d²/α²) · (d^2.5/(αε)) · d = d^7.5/(α³ε)`, up to logs, **not `d^6.5`**.

This appears in the Executive Summary, in Theorem 2.2 and in the runtime paragraph. The algorithm remains polynomial-time.

**M2. The simplified sample bound needs a hypothesis.** It silently drops `d log(1/α)/α`. That is valid only when
`log(1/α) ≲ d^1.5 √(log d · log(1/δ)) / ε`. It fails, for example, at `α = e^{-d²}` with constant ε and δ. Keep the additive term or
state the condition.

**M3. Low-precision inner loop is unproved.** Lemma 3 analyses only the final rounding of `B_r L_r^{-1}`. It does not cover
(a) rounding `ã_i` to `O(log(d/α))` bits, after which `⟨u*,ã_i⟩ > 0` holds only up to an additive error, (b) an inexact `L_r^{-1}`
from a low-precision eigendecomposition, or (c) OGD arithmetic error. I believe the claim, because the slack between 2.336 and
2.3 tolerates a relative error of about `1/(200D)` in `L_r^{-1}`, and (a) and (c) add `1/poly(d/α)` terms. A lemma is needed.

**M4. Privacy in the bit model.** Theorem 1 assumes exact continuous Gaussians, while the paper advertises bit complexity and
"unconditional" privacy. Either state the real-arithmetic assumption or use discrete Gaussians on rounded statistics, with
sensitivities adjusted for rounding.

**M5. The improvement over Ene et al. is overstated.** Their factor is `log²(d/(δβ)) = (log d + log 1/δ + log 1/β)²`, the square
of a *sum*. The true ratio (for `β ≥ e^{-d}`) is

`log²(d/(δβ)) / √log(1/δ)`, not `log^1.5(1/δ) · log²(d/β)`.

| `d, δ, β` | True ratio | Claimed ratio |
|---|---|---|
| `100, 1e-2, 1e-2` | 89 | 838 |
| `100, 1e-6, 1e-2` | 143 | 4,356 |
| `1000, 1e-9, 1e-3` | 262 | 18,007 |

(Constants ignored.) The improvement is real, at least `log^1.5(1/δ)`, but the product form is false. Fix both the summary and the
"Improvement highlight".

**M6. Misleading information-theoretic baseline.** The text says the bound "matches the `d^2.5` exponent of the inefficient
information-theoretic learner". On `{0,1}^d` there are at most `2^{d²}` halfspaces, so the exponential mechanism already gives a proper,
*pure*-DP, inefficient learner with `O(d²/(αε))` samples (plus the `log(1/β)` term). The method is therefore about `√d` above the
simple inefficient bound, not matching it.

**M7. Missing prior art.**
- *Full-matrix rescaling is not new.* Dadush–Végh–Zambelli (Math. of OR 2020, arXiv:1611.06427), Algorithm 3, uses a
  **multi-rank rescaling** by a weighted sum of `â_i â_iᵀ`. Lemma 3.7 there uses the same `det(I+X) ≥ 1 + tr X` argument. They
  also state that multi-rank needs a certificate of only `O(1/m)`, versus `O(1/(m√n))` for rank-1. Innovation 2 should be presented as a
  *privatization* of this idea. The claimed "full factor of `D`" saving also needs a specified comparator.
- *Qualitative polynomial-time learnability predates 2025.* Kaplan et al. (STOC 2025, App. B) record as folklore that the
  Dunagan–Vempala algorithm can be run in the SQ model and so made private via Blum et al. (2005). Ene et al. also call it folklore.
  "Recent breakthroughs showed … *is* possible" should be reworded: those papers formalized and quantified it. The section "Why Prior
  Standard Methods Fail" should discuss the SQ route.

### Minor points

- **m1 (Part A).**
  - Bun–Cohen–Desai's Theorem 7.5 assumes functional encryption, a nondeterministic-circuit lower bound and perfectly sound NIZKs, not literally "iO + OWF". The abstract describes these only as "roughly" iO-strength.
  - The `Õ(log* d)` DP sample complexity for the Bun–Zhandry class is asserted by "isomorphism" without proof, and concepts there also carry public parameters. It is unnecessary: `log|C| = poly(d)` already gives `poly(d)` private sample complexity.
- **m2.** The comparison table is out of date. Add Nissim et al. (arXiv:2504.19001, `Õ(d^5.5 log*|X|)`) and Karni–Tsfadia (arXiv:2610.05102, `Õ(d^2.5 log* L)`).
- **m3.** Ene et al. use add/remove neighbours and this paper uses replacement. This changes constants only, but say so.

---

## 4. Audit of `verify.py`

I ran it unmodified (Python 3.12, NumPy 2.5.5): **exit code 0, all tests pass, 183 s**. The reported errors, round counts and
determinants reproduce. It supports the algorithm as a *heuristic*, but it does **not** validate Theorem 2.

1. **Parameters are far from the theorem's.** Theorem values use the proof's explicit constants at `β = 0.1`:

   | `d` | Used `(n, R, K)` | Theorem `R` | Theorem `K` | Theorem `n` |
   |---|---|---|---|---|
   | 10 | `4e4, 60, 600` | 240 | `8.1e11` | `1.6e9` |
   | 16 | `1e5, 100, 900` | 607 | `1.9e12` | `4.8e9` |
   | 22 | `1.8e5, 150, 1200` | 1,164 | `3.6e12` | `1.1e10` |
   | 84 | `5e6, 900, 1000` | 20,091 | `4.9e13` | `3.4e11` |

   A smaller `R` also means less noise per round than Algorithm 1 prescribes. The step size differs as well.
2. **`dual_cert=True` is vacuous.** In all 8 non-halting rounds at `d=10`, the certificate's right side is about `−0.10`, because the OGD error is
   about `0.1` while the proof needs `8.9e-6`. The quantity the proof needs positive, `γZ − ‖p‖`, is **negative in every round**
   (−0.011 to −0.019). `u*ᵀMu*` exceeds the proof's bound `1/(32D)` in 5 of the 8. The observed progress is not explained by the proof's mechanism.
3. **`vol_ratio_lb` is not a volume bound.** It is evaluated at the single direction `w*`, while Lemma 3 needs the supremum over the cone.
4. **Test 4 is a simulation.** It uses 169 support points with noise scaled for `n = 5·10⁶`, and `P = 512` versus the prescribed
   `P ≈ 209,000`. Its docstring (256 bits, zero error, `n = 10⁶`) contradicts the code and the result (512 bits, 0.59%, `5·10⁶`).
5. **Test 5 checks sensitivities, not privacy.** It is consistent with Theorem 1 but cannot establish it.
6. **No scaling experiment** tests the `d^2.5` claim.

Please label these as empirical illustrations with untuned constants, and report the theorem's required `n` beside them.

---

## 5. Novelty assessment

**Ene–Nguyen–Nguyen–Vladu (APPROX 2025, arXiv:2507.10946): bound confirmed.** Theorem 1.1 reads
`O((d²/ε) √log(1/ρ₀) log²(d/(βδ)))` violated constraints, with the same margin notion. They quote Kaplan et al. as
`O(d⁵ log^1.5(1/ρ₀) polylog)`, matching the submission's table. arXiv lists only v1.

| Aspect | Assessment |
|---|---|
| Rate in `d` and `ρ₀` | Same as Ene et al.: `d² √log(1/ρ₀)`, i.e. `d^2.5 √log d` on the cube |
| Log factors | **Genuine improvement**: `log²(d/(δβ))` becomes `√log(1/δ)` for `β ≥ e^{-d}` |
| Versus Kaplan et al. (STOC 2025) | Large improvement (`d^6.5` to `d^2.5`), but Ene et al. already achieved it |
| Algorithm | New as a private algorithm, as far as I found: one-shot second-moment release with a hinge-OGD certificate and no propose-test-release |
| Non-private ingredients | Known (multi-rank rescaling, perceptron/OGD certificates) |
| Part A | Literature summary, no new result |

**Possible simpler explanation.** The log savings may come mostly from zCDP accounting. A back-of-envelope re-accounting of Ene et al.'s
algorithm (`d³ log(1/ρ₀)` noisy steps, per-step noise norm `O(1)`) also gives about `d² √(log(1/ρ₀) log(1/δ))/ε`, up to `log(·/β)` terms.
I have not proved this, since their propose-test-release step needs care. The authors should address it.

**2026 literature.** I found no paper achieving `d^2.5 √log d` or better in polynomial time for this problem. The closest are:
- **Karni–Tsfadia (arXiv:2610.05102, Oct 2026):** `Õ(d^2.5 log* L)` samples on grids, but the authors say it is "primarily information-theoretic" and may need super-polynomial time. They leave efficient versions open.
- **arXiv:2611.05208 (Nov 2026):** efficient private *agnostic* halfspaces under Gaussian or log-concave marginals. Different setting.
- **Dharangutte–Sanyal (arXiv:2610.41980, Oct 2026):** lower bound `Ω(d log* N)` for halfspaces on `[N]^d`, including improper learners. Cite it for the remaining gap.
- **Ene et al., positive LPs (arXiv:2604.26838):** packing and covering LPs. I saw only search summaries of this one.

This was a targeted search, not an exhaustive one, so very recent or unindexed work could be missing.

---

## 6. Path to acceptance

1. Correct the runtime to `Õ(d^7.5 √log(1/δ)/(α³ε))` (M1) and restore the VC term or its condition (M2).
2. State the true improvement factor (M5) and the `O(d²/(αε))` inefficient baseline (M6).
3. Credit multi-rank rescaling and the SQ folklore (M7).
4. Add the low-precision lemma (M3) and the arithmetic-model statement for privacy (M4).
5. Relabel the experiments (§4).
6. Change the headline from "Major Partial" to something like "polylogarithmic improvement via a simpler private algorithm".
