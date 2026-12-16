# Round-2 referee report: Open Problem #12, linear-time non-smooth DP-SCO

Reviewed: `SOLUTION.md`, `REVISION_NOTES.md` and `verify.py` as of 2026-12-15 15:37. Neither `SOLUTION.md` nor `verify.py` was modified. I checked Theorem 2 against the LaTeX source of Carmon et al. (arXiv 2301.00457v2), and the attributions against the sources of Menart–Nikolov (2511.13999) and Bassily–Guzmán–Menart (2107.05585).

## Verdict: MINOR REVISION

All the new proofs I was asked to audit are correct in substance. Theorem 2 now has a real proof, and no `1/ε` reappears. Every blocking item from Round 1 is resolved.

Two headline statements are still false as written, and both need only rewording:

1. **Theorem 1 does not improve the best private-proxy-oracle bound for all `d < n`.** It loses to Menart–Nikolov's DP-SGD, which is in the paper's own table, when `ε < n^{-1/4}` and `(εn)^{4/3} < d < n`.
2. **The stated open window is too large.** The paper's own results already give `Õ(n)` queries for every `d` once `ε ≤ n^{-1/4}`.

Theorem 2 also needs five small repairs (M3–M7). None of them changes an exponent.

## Status of the Round-1 findings

| Round-1 finding | Status |
|---|---|
| Corollary 4B false as a barrier | **Resolved.** Withdrawn. Remark 4 is correctly limited to uniform-batch templates and includes the counterexample. |
| Theorem 2: multilevel oracle missing | **Resolved** (Lemma 2B). |
| Theorem 2: Poisson vs. with-replacement mismatch | **Resolved.** With-replacement sampling is kept throughout. |
| Theorem 2: top-level bias gap inherited from Carmon et al. v2 | **Resolved.** The gap is real and the repair works. |
| Theorem 2: "exact minimax risk" and pure-RDP claims | **Resolved.** Dropped. |
| Lemma 1(1): constant and degenerate `Tq` range | **Resolved.** |
| Lemma 1(2): citation did not cover the needed range | **Resolved.** New direct proof is correct. |
| Theorem 1: Step 3 remark, late phases, `n^{-1/22}` claim | **Resolved.** |
| Theorem 3: finite-`T` average, form of `f₁`, meaning of `R` | **Resolved.** |
| Proposition 4: exponent, null bound, range of `q` | **Resolved.** |
| Attribution and table rows | **Resolved**, except for the new overclaim in M1. |
| `verify.py`: numpy dependency, missing assertions | **Resolved.** Runs on the standard library and exits 0. |

---

## Required corrections

### M1. Theorem 1 is not the best private-oracle bound for all `d < n`
*Verdict item 1, the Section 4 introduction, the "Vs. KLL21" bullet, and Section 6.1.*

The comparison `min(AFKT21, KLL21)` comes from a Menart–Nikolov table that explicitly ignores privacy-parameter dependence. Their own Theorem 2 (DP-SGD, also a private-oracle method) is stronger at small `ε`.

- For `d > ε²n`, Theorem 1 costs `(εn)^{3/2}/d^{1/8}` and their DP-SGD costs `(εn)²/√d`.
- DP-SGD is cheaper exactly when `d > (εn)^{4/3}`. That range falls below `n` once `ε < n^{-1/4}`.
- **Example:** at `ε = n^{-1/2}, d = n^{0.96}`, Theorem 1 gives `n^{0.60}` and DP-SGD gives `n^{0.52}`.
- The claim also contradicts Section 6.1, which says DP-SGD is *optimal* in this model for `d ≳ (εn)^{4/3}`.

**Fix:** claim the improvement for `d < min(n, (εn)^{4/3})`. This equals all `d < n` when `ε ≥ n^{-1/4}`. The comparison with KLL21 alone can stay.

My Round-1 report suggested this selling point without the `ε` restriction, so the imprecision is partly mine.

### M2. The open window is overstated, and a result is being undersold
*Verdict line and Section 6.*

The text says the problem is open for `d ∈ (√n, ε²n²)`. The combined bound already gives more:

- The second term of Theorem 2 is at most `(εn)^{4/3}`, which is at most `n` when `ε ≤ n^{-1/4}`. The problem is then solved up to polylogs in queries and risk, for **every** `d`.
- For larger `ε`, DP-SGD costs `ε²n²/√d ≤ n` once `d ≥ ε⁴n²`.

**Fix:** the window left open by these results is `ε ≫ n^{-1/4}` and `√n ≪ d ≪ ε⁴n²`, up to polylogs. State the case `ε ≤ n^{-1/4}` as a corollary. It is arguably the cleanest consequence of removing the `1/ε`, because Carmon et al.'s `ε^{1/3}n^{4/3}` does not give it.

### M3. Theorem 2: line-search calls are undercounted
Carmon et al.'s ball-acceleration proposition allows up to `C_ba·log(Rκ/r)` line-search calls **per iteration**. Step 3 counts only one invocation of Algorithm 5.

- `M_tot` should be `O(K ln³ n)`, not `O(K ln² n)`. This matters because `δ_call` is defined from it.
- The failure probability should be `ζ = 1/(κ·M_out·C_ba·log(Rκ/r))`, since the union bound is over all calls. Carmon et al. make the same slip.
- The query bound gains one log, hidden by `Õ`.

The privacy budget still closes. I re-evaluated both sums with every log included (constants set to 1), over a `(d, ε)` grid. The largest line-search sum was more than 1,000 times smaller than the largest proximal sum.

### M4. Theorem 2: aborting to `0` is wrong inside the restarts
On the bad event `G^c`, Step 3 outputs `0`, at a cost of up to `LR·Pr[G^c]`. That is fine for one ERM call centred at the origin. Step 5 reuses the solver in restarts and localization phases whose target error is far below `LR/κ`, with `λ_i` growing like `8^i`. There, `LR·Pr[G^c]` is not negligible.

**Fix:** abort to the *current centre*, meaning the previous private output. Because `G` is independent of the data and history, the cost becomes `L·R_i·Pr[G^c]`, with `R_i` the current radius. Use the same rule when the line search fails.

### M5. Theorem 2: the domain alternative is not justified
The theorem allows `W = B(0, R/2)` with no extension assumption. ReSQue evaluates subgradients at `x̄ + ξ` with unbounded Gaussian `ξ`, so `f` must be convex and Lipschitz on all of `R^d`, as in Carmon et al.'s Problem 2. Theorem 1's shrinking trick does not carry over directly, because Gaussian noise is not bounded.

**Fix:** assume the `R^d` convention, or add a truncation argument.

### M6. Lemmas 2A and 2B: two constants
- **Lemma 2A** uses the threshold `ρ/r ≥ 1728 ln²(·)`. That is the constant for the *unregularized* algorithm. Carmon et al. adjust it by a factor of 2 for Algorithm 2-reg, so use `3456`.
- **Lemma 2B** states `E‖x_j − x*‖² ≤ 2^{-j}·2C_sc(…)`, then bounds the level sum with `6C_sc`. The stated bound gives `12C_sc`, so the final `16C_sc` should be about `32C_sc`. This slip is also in the source.

Both are absorbed by the choice of `C`.

### M7. "Complete self-contained, gap-free proof" is too strong
The proof relies on Carmon et al.'s Lemma 5 (drift bound), Lemma 6, Proposition 2, Proposition 8, the utility part of Theorem 3, and Corollary 3. Corollary 3 is itself only sketched there. Say "complete modulo the following cited results" and list them.

---

## Audit of the new proofs

### Lemma 1(1): correct
I rederived each step: both amplification directions, two-step group privacy, the `δ` budget, and the composition sum. Substituting `ε₀` and `δ₀` gives exactly the stated formula with `7.5` in place of `8`, so the constant now follows. The case `Tq ≤ δ` is covered by `max(1, Tq)`.

### Lemma 1(2): correct
- **Set-up.** The convexity argument for `e^x/x²`, the bound `λq·e^{z/s} ≤ z²/16` and the inequality `λq/s² < 1/64` all hold.
- **Case 1.** The three regions contribute at most 31.7, 1.6 and 8.5. The first rests on a numerical integral, which I evaluated independently as 31.609.
- **Case 2.** The exponent comparison at the end needs `(4 − 16/15)/2 ≥ ln 4`, that is `1.467 ≥ 1.386`. It holds.
- **Lift to replacement.** The weak triangle inequality, `α ≤ 5 ln(1/δ)/ε`, and the constants `8` and `26` are right.
- **Independent test.** Direct quadrature at 60 random off-grid points, with `λ` up to 30,000, gave a maximum ratio of 0.516 against the proved 42. The bound is valid but very loose.

Citation fix: the triangle inequality is Mironov (2017) Proposition 11, not Proposition 2. The proof also uses Mironov–Talwar–Zhang Theorem 5, so "self-contained" needs that caveat.

### Theorem 2: correct up to M3–M7

**Lemma 2A.**
- Carmon et al.'s Lemma 5 holds for a fixed index sequence, every `α > 1`, and any `N`. Using it for `N > n/60` is therefore legitimate.
- Case A: the conversion, the mixture amplification `e^{3sε₀}` and the `δ` total are right. Case B: the Chernoff step and the constant `215` are right. A 200,000-point random test of these inequalities found no violation.
- Converting to `(ε, δ)`-DP *before* amplifying is what removes the `β = O(ε)` restriction. This is the key step, and it is sound.
- The geometric sum over Algorithm 3's restarts is below 2.42, so the factor 4 is safe.

**Lemma 2B.**
- The telescoping identity and the bias bound are correct.
- The source gap is real. At the original top level the bias is of order `(L/λ)·√d/(β√(T₃n))`, not `√d/(βn)`.
- On the Experiment 2D grid, the original tower violates the bias requirement at 125 of 420 points and the extended tower at none.

**Composition.**
- Pre-sampling the levels independently of the data makes the schedule fixed, so heterogeneous advanced composition applies.
- At the top level, `E[M_j]` does not vanish because `2^{j_max} = Θ(K)`, so the Chernoff bound is valid.
- The squared sum is at most `ln⁷(n/δ)·(κ²d + β²κ⁴/K)/n²`. The `ln⁴` factors in `κ` and `β` supply `ln⁸`, leaving the needed `ε²/ln(n/δ)`.
- The choice of constants is not circular: fix `C` first, then `c₂`.

**No `1/ε`.** The only candidate is `κ³√d/(εn) = κ²·(κ√d/(εn))`, which is at most `κ²`. The claimed query bound follows.

**Step 5.** The `ln ln n` loss from splitting the budget fits within the extra `ln^{0.5}`, which explains `ln^{4.5}`. Query counts decay geometrically across phases.

### Theorem 3, `d = 2`: correct
- The base case, the step `arctan(x) ≤ 2 arctan(x/2)`, and the comparison with `φ_t` hold for all `t ≥ 2` when `ε' ≤ 1/8`.
- The cosine bound, the sum and the Bernoulli step are right, so the finite-`T` statement holds for every `T ≥ 1`.
- I also tested `ε = 0.1` and `0.25` for `T < 60` and `T = 500, 5000`, coarser tolerances than `verify.py` uses. Every bound held.

Two presentation fixes: set `ε' = ε/3` at the start instead of changing it from `ε/2` midway, and make the index of `u_t` agree between the statement (`f_t` uses `u_t`) and the proof (`f_{t+1}` uses `u_t`).

### Proposition 4: correct
The tail exponent, `e^ε/√C ≤ 1` via `(y−1)(3−y) ≥ 0`, the truncation to `⌈1/q⌉` steps, and the final `0.606 − 0.125 = 0.481` all check out.

### Theorem 1: repairs correct
The Step 3 argument, the full-batch branch and the corrected Carmon comparison all hold. "Exact minimax risk" in Part 1 relies on `δ < 1/(2n)` from the problem set-up, because it needs `ln(n/δ) = O(ln(1/δ))`. Repeat that hypothesis in the theorem.

## Prior-work table

| Row | Check |
|---|---|
| AFKT21, `min(n^{3/2}, εn²/√d)` | Matches Carmon et al.'s table. |
| KLL21, with `ε` dependence | Matches Carmon et al.'s table. |
| Menart–Nikolov Thm 2 | Matches. It is stated for ERM, with SCO through their reduction, so add that note. |
| Menart–Nikolov lower bound | Matches. Tight for `d ≥ 1/α⁴`, as stated. |
| BGM21 Thm 6, `O(n log n)` | Matches. |

## `verify.py`

It ran to completion with exit code 0 in about 4.5 s of CPU, and its output matches Section 8. Three descriptions should be tightened:

- **Experiment 2D** checks exponents only, with no logs or constants. Its docstring also lists a variance check that is not among the assertions.
- **Experiment 4** prints "strictly better for all d < n" but asserts only `≤`. On a finer grid there is one tie with KLL21, at `d = 1, ε = n^{-1/2}`.
- **Experiment 4** never compares Theorem 1 with the Menart–Nikolov DP-SGD row. That comparison would have caught M1.

## Conclusion

The defensible contributions are now proved: Theorem 1 in its corrected range, Theorem 2 modulo its cited ingredients, and the two-dimensional instability example. After M1–M7 I would recommend acceptance as a partial-progress paper. These are text-level edits, and I do not need to see another full proof. The general problem remains open, as the authors say.
