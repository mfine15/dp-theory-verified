# Round-2 Referee Report: Open Problem #6 (Efficient DP Learning of Margin-Free Halfspaces)

**Verdict: `MINOR REVISION`**

The mathematics now holds. All ten Round-1 items (M1–M7, m1–m3) are fixed in substance. I re-derived Lemma 4 line by line and found
**no rounding or eigendecomposition bug**. The privacy claim of Remark 1 is correct for rational noise variances.

I am not marking this `ACCEPT` because of two defects in newly written material:

- **R1.** Remark 1 says event E5 carries over to discrete Gaussians "unchanged". The cited argument does not show that. The conclusion
  survives with the existing constants; a short replacement proof is in §3.
- **R2.** One of the five points in the new Test 6B scaling sweep is a run on which Algorithm 1 would have output `⊥`.

Both are local edits. Neither affects Theorem 1, Lemma 4 or the rates in Theorem 2, and I do not need to see another round.

Reviewed: `SOLUTION.md` (sha256 `0a264862…`), `verify.py` (sha256 `63448065…`). I modified neither.

---

## 1. Status of the Round-1 items

| Item | Status | Check |
|---|---|---|
| M1 runtime | **Fixed** | `R·K·n·d = d^7.5 log^1.5 d √log(1/δ)/(α³ε)` in all four places. The bit count `R·n·d²·P = n d⁶ log² d`, i.e. `Õ(d^8.5/(αε))`, is also right. |
| M2 VC term | **Fixed** | Term restored. The stated condition on `log(1/α)` is exactly the one needed. |
| M3 low-precision lemma | **Fixed** | Lemma 4 is correct; see §2. |
| M4 bit-model privacy | **Fixed for privacy**; one utility gap | See §3 and R1. |
| M5 improvement factor | **Fixed** | `log²(d/(δβ))/√log(1/δ)`, and the lower bound `log^1.5(1/δ)` is valid. |
| M6 inefficient baseline | **Fixed** | Exponential mechanism added. The gap `√(d log d)·√log(1/δ)` is correct. |
| M7 prior art | **Fixed** | I checked the credit to Dadush–Végh–Zambelli against arXiv:1611.06427 (Algorithm 3, Lemma 3.7, `O(1/m)` vs `O(1/(m√n))`). SQ folklore is credited. |
| m1 Part A assumptions | **Fixed** | Correct assumptions for Thm 7.5; the `log*` claim is replaced by `log\|C\| = poly(d)`. |
| m2 table | **Fixed** | Both papers added, and the `Ω(d log* N)` lower bound is cited. |
| m3 neighbour relation | **Fixed**, small misstatement | See N4. |
| Headline | **Fixed** | Now "Polylogarithmic Improvement via a Simpler Private Algorithm". |
| `verify.py` audit | **Mostly fixed** | See §4. |

The Lemma 2 constant change (`4 → 1`, so `K = ⌈16/ξ²⌉`) is correct and is carried through E1–E5 consistently. I re-derived all five events
for continuous Gaussians: E1–E3 give `R_OGD ≤ ξ/2 + ξ/6 + ξ/6 = 5ξ/6`, E4 gives `ξ/6 = α_emp/(3072D)`, and E5 gives `ξ/3 = α_emp/(1536D)`.

---

## 2. Lemma 4, line by line

| Step | Verdict | Note |
|---|---|---|
| (a) `ε_a ≤ 8Du ≤ 1/(2048D)` | **Correct** | Truncation, norm error and the `(1+4Du)` safety factor fit inside `8Du` for `D ≥ 2`. |
| (a1) `t² ≤ t + 2ε_a` on `(−ε_a, 1]` | **Correct** | Handles negative inner products. Holds for every `u*` in the cone, not only `w*`. |
| (a2) `tr M̂ ≥ 1 − 2ε_a` | **Correct** | |
| (a3) `err ≤ (8/7)·Ĉ` | **Correct** | `ε_a/γ ≤ 1/64`, so the true factor is 64/63. A rounded `‖û‖` slightly above 1 is absorbed. |
| (b) Discontinuous indicator | **Correct** | Checked all three sign cases. The error is `ε_dot`, not `2ε_dot`; the text should say "by cases", since "both lie in `[−ε,ε]`" alone gives only `2ε`. |
| (b) Telescoping with `δ_g`, `δ_upd` | **Correct** | All five terms of `R_fp` re-derived, including `4‖δ_upd‖/(2ηK)`. |
| (b) `R_fp ≤ ξ/6` | **Correct** | The binding term is `16c₀Du/ξ`, which needs `u ≲ α²/D³`. Hence `p_in = O(log(D/α) + log log n)`. |
| (b) Uses `avg‖g̃‖² ≤ 4` from E1 | **Fine** | E1 is not a hypothesis of the lemma, but (i') alone gives `avg‖g̃‖² ≤ 40/3`, which is enough. |
| (b) Halting | **Correct** | `(8/7)(5/8) = 5/7 < 1`, and `û ≠ 0` because `Ĉ(0) = 1`. |
| (b) Spectral budget | **Correct** | `12/1536 + 8/1536 + 3/1536 = 23/1536 < 24/1536`. The `O(u)` remainder has room `1/(1536D)`. |
| (c) `f` is 4-Lipschitz; Frobenius bound | **Correct** | The doubly-weighted sum identity is valid and needs no eigengap. Largest observed ratio in 20,000 random trials: 3.990. |
| (c) Backward stability | **Correct** | Standard form: nearby exact orthogonal `Q₀` plus small backward error. No eigenvector accuracy is assumed, which is the usual mistake here. |
| (c) Conditioning on all inputs | **Correct** | Depends only on clipping and near-orthogonality, so a huge `‖Ĥ‖` is harmless. |
| (c) `‖Δ_eig‖ ≤ 1/(1000D)` | **Correct** | |
| Combination | **Correct** | `65/(1024D)`, `e^{65/256} = 1.28905 < 1.2891`, `2.998/1.2891 = 2.3257`, and `× 0.997 = 2.3187 > 2.31`. |
| `P`-bit rounding of `B_r` | **Correct** | Per-round loss only, as in Round 1. |

**Numerical checks I added (outside `verify.py`).**

- I ran the OGD loop in emulated 8- to 20-bit arithmetic with pairwise summation, measured every rounding error, and tested
  `γZ − ‖p̂‖ ≥ L − R_OGD − R_fp`. There were 0 violations in 80 runs. The smallest slack was 0.02, so this is a consistency check, not a tight one.
- I ran `float32` eigendecompositions up to `D = 200`, including matrices of norm about `10⁴` and above. `σ_min(L̂⁻¹) ≥ 0.2425` (bound: 0.2) and
  `σ_max ≤ 1.0000004`. On the matrices with `‖Ĥ‖ ≤ 2`, the error was at most `0.19·D²u`.

---

## 3. Remark 1

**Privacy: correct.**

- Per-example deterministic rounding keeps each summand a function of `a_i` and the public transcript.
- Exact integer accumulation preserves the sensitivities `2/n, 1/n, 1/n, 2/n`.
- The scaling `1 − 2DΔ_grid` covers the Frobenius rounding error, which is at most `DΔ_grid/2`.
- With the scale `nσ/Δ_grid`, the zCDP parameter equals the continuous one. I confirmed the Rényi bound numerically, for scales as small as 0.3.

**R1 (required). E5 does not transfer "unchanged".** Remark 1 argues that one-dimensional subgaussian tails imply all of E1–E5.

- E1–E4 are fine. The chi-square-type MGF bound `E e^{sX²} ≤ (1−2sσ²)^{−1/2}` and the martingale bound need only the subgaussian MGF.
- E5 uses Gordon / Davidson–Szarek, which rests on a *Gaussian comparison* inequality. Entrywise subgaussianity does not give the constant `2√D + √(2 ln(1/β₀))`.

The bound Lemma 4 needs, `‖E‖ ≤ 3α_emp/(2048D) = 0.75ξ`, still follows from the **existing** sample threshold. Suggested text:

> For a unit vector `x`, `xᵀEx = ⟨E₀, xxᵀ⟩` is subgaussian with variance proxy `σ_M²`, since `‖xxᵀ‖_F = 1`. Take a 0.06-net of the sphere, of size at
> most `34.4^D`. Since `E` is symmetric, `‖E‖ ≤ max_net |xᵀEx| / 0.88`. A union bound gives, with probability at least `1 − β₀` and for `D ≥ 2`,
> `‖E‖ ≤ σ_M (4√D + 1.14√(2 ln(1/β₀))) ≤ 4.5 · σ_M (√D + √(2 ln(1/β₀))) ≤ 4.5 · ξ/6 = 0.75ξ`.

**N1. Rational variance.** The exact sampler of Canonne–Kamath–Steinke (Theorem 32) takes `σ² ∈ ℚ`, but `ρ` here is irrational in general. Say that `ρ` is
replaced by a rational `ρ' ≤ ρ` with negligible relative error.

**N2. Citations** (checked against arXiv:2004.00010). The multivariate result is **Theorem 14**, not "Prop. 14". The same-constant subgaussian tail and
variance bound is **Corollary 17**. Proposition 25 compares `P[X ≥ m]` with the Gaussian tail at `m − 1`, so it does not say "exact same".

---

## 4. `verify.py`

I ran it unmodified: **exit code 0, all tests pass, 189 s**. The table in `SOLUTION.md` reproduces, apart from timings. The Round-1 complaints about vacuous
certificates, the `w*`-direction proxy, the Test 4 docstring and the Test 5 label are resolved. Test 0 is a real improvement: its certificates are
non-vacuous and its volume ratios are exact.

**R2 (required). Test 6B counts a run that Algorithm 1 would fail.**

- At `d=6, n=2000` the log shows `rounds=30/30`. I checked, and the run **never halted**: in the last round `C̃ = 0.139` against a threshold of 0.025.
- Algorithm 1 outputs `⊥` in that case. The code instead returns the last `B ū`, which happens to have zero test error.
- Requiring a halt moves this point to `n = 4000` and changes the fitted slope from `d^1.92` to `d^1.72`.
- The search also uses only powers of two times 1000, so a five-point slope says little either way.

Return `None` when the loop is exhausted, require a halt in the sweep, and call the slope indicative only.

**N3. "Proof-regime" overstates Test 0.**

- It checks the *conclusions* of Lemmas 2–4 non-vacuously, but hypothesis (i), `R_OGD ≤ ξ`, is not met. The term `1/(2ηK) = 1.0e-3` alone is about `6ξ`
  (`ξ = 1.6e-4`), and the theorem's `K` would be `6.0e8`, not `2.5e5`.
- `float32` is also coarser than Lemma 4's own sufficient condition at these parameters.
- The data are real-valued rows, not `{0,1}^d` examples.
- "Non-vacuous certificate regime" would be accurate. Apply the same wording in the `SOLUTION.md` table.

---

## 5. Optional polish

- **N4.** "At most a factor of 2 in privacy parameters" is true for `ε` only. Going from add/remove to replacement maps `(ε, δ)` to `(2ε, (1+e^ε)δ)`.
- **N5.** Lemma 4 states `σ_min(L̂⁻¹) ≥ 1/5` and `σ_max(L̂⁻¹) ≤ 2`, then concludes `σ_min(B_r) ≥ 5^{−r}/2`. Because of the power-of-2 rescaling, the argument needs the *ratio*.
  The stated pair gives only `10^{−r}`, which would miss `2^{−3R}`. The proof's sharper values (0.2325 and 1.01, ratio 0.2302 > 1/5) do give the claim. State `σ_max ≤ 1.01`.
- **N6.** "`B_r û` computed exactly in `(P + p_in)`-bit fixed point" needs `û` on a `2^{−p_in}` grid, not in floating point with free exponents. Quantize `û` *before* evaluating `Ĉ`;
  the extra error is at most `√D·u`.
- **N7.** Theorem 2.1 allows arbitrary real `a_i`, while Lemma 4 and the `P`-bit analysis assume integer `a_i` with `‖a_i‖ ≥ 1`. Say that the bit-model claims cover integer (or rescaled rational) data.

---

## 6. Required for acceptance

1. Replace the E5 justification in Remark 1 (R1), and add the rational-variance remark and corrected citations (N1, N2).
2. Fix the non-halting case in Test 6B and update the reported slope (R2).
3. Relabel Test 0 (N3).

N4–N7 are at the authors' discretion.

**Scope of this review.** I checked the proofs by hand and with the numerical tests above. I checked the Canonne–Kamath–Steinke and Dadush–Végh–Zambelli citations at the source.
I did not repeat the Round-1 novelty search or re-verify the other citations.
