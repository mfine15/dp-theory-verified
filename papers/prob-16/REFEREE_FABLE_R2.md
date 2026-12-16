# Round-2 referee report: Open Problem #16, round hierarchy in interactive LDP

## Verdict: `MINOR REVISION`

Every mathematical defect from round 1 is correctly repaired. I re-derived all four parts of Theorem 1 and all of Theorem 2, and found no error in any theorem, lemma, corollary or proof.

What remains is text and test quality:

1. One new side remark about q! is false (N1).
2. The paper mislabels its own test mechanism, and adaptive budget splitting in general, as "non-compositional" (N2).
3. `verify.py` is described as "mutation-resistant", but three of the five round-1 mutations still pass (N3).
4. Two citations are wrong (N4).

No theorem statement or proof needs to change, and no further mathematical review is needed once these are fixed.

## 1. Status of the round-1 items

| Item | Status | What I checked |
|---|---|---|
| **B1** tightness claim | **Fixed**, one false side remark (N1) | Ratio chain C(d,q)/C(d−L,q) ≤ (1+L/(d−2L))^q ≤ e^{2qL/d} re-derived. Also checked numerically for d from 8 to 197 in steps of 3, plus 400 and 1024, with all L ≤ d/4 and all k. For L ≤ √d the ratio never exceeds e^{1.21}. m_{k−1} = 0 at k ∈ {1, L}, so the endpoint claim holds. |
| **B2** k = L | **Fixed** | With q = 1 and m_t = 0, the hybrid is P₀ in every round. Lemma 4.1, both KL bounds and the tagged bound hold unchanged. |
| **B3** Theorem 1(4), small nε | **Fixed** | See Section 2. |
| **B4** Theorem 2(3) sampling | **Fixed** | See Section 2. |
| **B5** accuracy caveat | **Fixed** | Remark 3.2 is correct: (1/8L²)/(1/4L) = 1/(2L). It is repeated in the summary and in Corollaries 1.2 and 1.3. |
| **Corollary 1.1** | **Fixed** | Gap d/(r² log d) against blackboard and d/(r log d) against sequential. Polynomial for r ≤ d^{1/2−c}, and ω(1) for r = o(√(d/log d)). |
| **Corollaries 1.2, 1.3** | **Hold** | Including the (d/log d)^q form when L = ⌈log₂ d⌉. |
| **Theorem 1(1) wording** | **Fixed** | Now reads "n = … samples suffice". |
| **Reachability, non-discrete messages** | **Fixed** | Densities relative to the P₀ marginal exist and lie in [e^{−ε}, e^{ε}]. |
| **Partial-resolution framing** | **Fixed** | The verdict line, summary, table, Section 2 and Remark 3.3 all say natural SCO, halfspaces and decision lists remain open. |
| **Missing citations** | **Added**, two errors (N4) | All papers requested in round 1 are cited and compared. |
| **`verify.py` overhaul** | **Partly fixed** (N3) | Much better than before, but the "mutation-resistant" claim is not accurate. |

## 2. The two substantive proof repairs

**Theorem 1(4).**

- *The case split is exhaustive.* If ε ≥ 1 then n·min(ε,1) ≥ 1, so Case 1 forces ε < 1.
- *Case 1.* Adding p ≤ e^ε q + δ and 1−q ≤ e^ε(1−p) + δ gives (e^ε+1)(p−q) ≤ e^ε − 1 + 2δ, as claimed. The total is below 1/50 + 1/100 = 3/100. Telescoping is valid because each user speaks once. Success is then at most 1/6 + 3/100 < 2/3.
- *Case 2.* δ ≤ ¼·min(ε,1)(1−e^{−ε}) follows directly. The constants 97/150, 12/25, 288/625 and 768/625 are all correct.
- *Numerics.* 400,000 random (ε, n) pairs, with ε from 10^{−6} to about 30, gave no violation in either case.

**Theorem 2(3).**

- Drawing B_i uniformly from 𝓑_t gives each candidate set n₀/|𝓑_t| samples, with |𝓑_t| ≤ (3/2)·C(d,q). The lost factor q is gone.
- The signal is 1/L, the Bernstein exponent is n₀γ²/(10L²|𝓑_t|), and the constant 15 is correct.
- I evaluated the exact union bound for both protocols at the stated n, for five (d, L) pairs up to (64, 16), all k, and four values of ε. It was at most 1/3 every time.

## 3. Independent check of the blackboard bound

I wrote separate code for this and did not reuse the `verify.py` checks.

- **Factorisation with explicit private coins.** Summing over (x₀, r₀, x₁, r₁) directly matches the product form to 2e-16. `verify.py` integrates R out per user first, so it assumes this step.
- **k < L inside d ≥ 4L.** I ran (d, L, k) = (12, 3, 2) over all 1320 index tuples. `verify.py` covers the blackboard KL bound with k < L only at d = 5, outside the hypothesis.
- **Genuinely non-compositional protocols.** I built kernels where the two rounds each lose up to the full ε (2ε in total) while the whole transcript stays ε-LDP.
- **Result.** Theorem 1(3) was never violated. The largest observed KL was about 0.2% of the bound. These runs support the structure of the proof, not its constants.
- **Tagged contraction.** I computed the true top eigenvalue in five cases. It matches the formula, with ratios 0.667 to 0.867.

## 4. Remaining issues

**N1. False remark about q!** (`SOLUTION.md` lines 15 and 110)

- The paper says q! is "super-polynomial in L when q = ω(1)", and that d^q is tight up to poly(L) "only when q = O(1)". Both are false.
- *Counterexample:* q ≈ log L / log log L is ω(1), yet q! ≤ L. At L = 2^1000 and q = 105, log(q!)/log L = 0.56.
- *Fix:* q! is poly(L) exactly when q = O(log L / log log L). The d = 2^L example in the text is correct and can stay. No theorem uses this remark.

**N2. "Non-compositional" is used incorrectly.** (`SOLUTION.md` lines 65 and 376, `verify.py` lines 12, 272 and 289, `REVISION_NOTES.md` line 52)

- The paper describes non-compositional protocols as those "where users allocate privacy budget adaptively based on the blackboard history". Joseph–Mao–Neel–Roth define k-compositional by the per-round losses summing to at most kε along the transcript. They state that simple compositionality still applies when the ε_t are chosen adaptively (their footnote 3).
- Test 2's mechanism spends 0.35ε and then at most 0.65ε. I measured the summed per-round loss at exactly 1.0ε, so it **is compositional**. The non-compositional case is never tested.
- The proof of Theorem 1(3) does cover non-compositional protocols. Only the description and the test are wrong.
- *Fix:* define it as "per-round losses can sum to more than ε". Either relabel the test "adaptive budget split" or use a real example, such as Example 2.2 of that paper.

**N3. `verify.py` is not "mutation-resistant".** The unmodified script passes in about 10 seconds. Results after mutation:

| Mutation | Result |
|---|---|
| Round 1: Test 1 KL bound ÷ 10 | **still passes** |
| Round 1: Test 2 blackboard bounds ÷ 500 | **still passes** (also at ÷ 3000) |
| Round 1: Test 3 excess-risk bound × 1.9 | **still passes** |
| Round 1: Test 2 denominators replaced by constants | caught |
| Round 1: Test 2 hybrid truncated at the wrong level | caught |
| New: Lemma 4.1 constant ÷ 1.6 | caught |
| New: old size-first sampling in Theorem 2(3) | caught, narrowly (11/15 against a threshold of 12) |
| New: hybrid round 1 truncated at m₂ instead of m₁ | **passes** |

- The × 1.9 case is legitimate slack, because the true minimum ratio is 1.94. The separate exact-ratio check on the last block is a good addition.
- The KL tests are loose because the test channels are far from extremal. That is acceptable if stated.
- Test 3d only compares two closed-form expressions. It does not compute a spectral norm, although the docstring and revision notes say so.
- At d = 8 the full-transcript brute-force check covers only the transcripts with z₁ = z₂ for user 0, which is half of them (line 409). The text does not say this.
- *Fix:* drop "mutation-resistant", state the KL slack, and correct the two descriptions above.

**N4. Citation errors.**

- *Locally Private Hypothesis Selection* (line 61) omits Gautam **Kamath**. The authors are Gopi, Kamath, Kulkarni, Nikolov, Wu and Zhang ([PMLR 125](https://proceedings.mlr.press/v125/gopi20a.html)).
- The 2023 Abbe–Boix-Adserà–Misiakiewicz leap-complexity paper appeared at **COLT 2023**, not NeurIPS 2023 (lines 9 and 80; [PMLR 195](https://proceedings.mlr.press/v195/abbe23a.html)).

**N5. Small wording points (optional).**

- Line 66 says both papers name all three open questions. Daniely–Feldman name halfspaces and decision lists; Dagan–Feldman name linear classification and convex optimisation. Split the attribution.
- "Exact k-round hierarchy" in the verdict line overstates the result. The bounds match only up to poly(L)·log d, and only in the stated regime. For fixed L, ⌈L/k⌉ is constant over ranges of k, so consecutive rounds are not always separated. Drop "Exact".
- Audit item 2 (line 351) says non-interactive estimation "requires Θ(C(d,L)/ε²)", which is below the paper's own lower bound Ω(L²·C(d,L)/ε²). It should include the L² and log factors needed for accuracy 1/L.
- Lemma 4.2 is the Bhatia–Davis inequality. Popoviciu's bound is the weaker (b−a)²/4.
- The `verify.py` header at line 98 still says "Lemma 3.1".

## 5. Scope of this review

- The source statement of Problem #16 is still not in the folder, so I could not compare the claims with its exact wording.
- I checked the compositionality, pointer-chasing and open-question statements against the arXiv text of the four papers concerned. I did not repeat the round-1 novelty search.
- I did not modify `SOLUTION.md` or `verify.py`.

## 6. Required before acceptance

1. Correct the q! remark in both places (N1).
2. Correct the definition of "non-compositional" and relabel or replace the Test 2 mechanism (N2).
3. Make the claims about `verify.py` match what it does (N3).
4. Fix the two citations (N4).
