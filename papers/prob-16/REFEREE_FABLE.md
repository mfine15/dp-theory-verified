# Referee report: Open Problem #16, round hierarchy in interactive LDP

## Verdict: `MINOR REVISION`

The core mathematics is correct. The fully interactive lower bound, Theorem 1(3), survives a deliberate attempt to break it. I found no fatal flaw in any lower bound.

Four statements need correction:

1. The headline claim of tightness "up to poly(L) log d" is false as written.
2. Theorem 1(4) is missing a case.
3. The SCO upper bound in Theorem 2(3) is off by a factor of ⌈L/k⌉ for the protocol described.
4. The k = L lower bound is claimed in the summary table but excluded by the theorem.

All four have short repairs, given below. The label "PROVED (Full)" is also too strong. The result depends on accepting staircase learning as "natural", and the SCO part is a contrived encoding that leaves the well-known convex/halfspace round question open. The source statement of Problem #16 was not in the folder, so I could not check the claim against its exact wording.

## 1. Soundness table

| Statement | Status | Comment |
|---|---|---|
| Thm 1(1), k-round sequential upper bound | **Holds** | Bernstein constants (32 → 40 → 60), union bound and ordered decoding all check. "n ≤" should read "n = k⌈·⌉ suffices". |
| Lemma 3.1, Fourier contraction | **Holds** | Exact top eigenvalue computed for 13 (d, L, k, t) cases with d ≥ 4L. It is 0.67–0.87 of the claimed constant, so the lemma is correct and nearly sharp. |
| Lemmas 3.2 and 3.3 | **Hold** | |
| Thm 1(2), sequential pure-LDP lower bound | **Holds** | Adaptive batch sizes are handled correctly. Constant 4L²/3 verified. |
| **Thm 1(3), blackboard pure-LDP lower bound** | **Holds** | See Section 2. Constant L²/(3k e^{3ε}(e^ε−1)²) verified. |
| Lemma 3.4, truncation to 5ε-LDP | **Holds** under its own hypothesis | |
| Thm 1(4), (ε,δ) sequential lower bound | **Gap, repairable** | Lemma 3.4's hypothesis does not follow from the theorem's when n < 1/(25ε). |
| Cor 1.1, r vs r+1 | **Holds** | The gap is polynomial for fixed r or r ≤ d^{1/2−c}. For all r = o(√(d/log d)) it is only ω(1), not "polynomial". |
| Cor 1.2 and 1.3 | **Hold** | |
| Table: "tight up to poly(L) log d for all 1 ≤ k ≤ L ≤ d/4" | **False as stated** | See B1. |
| Table: lower bound at k = L | **Not proved as stated** | True, with the same proof. See B2. |
| Thm 2(1), convex and 1-Lipschitz | **Holds** | |
| Thm 2(2), excess-risk inequality | **Holds** | Slice identity, α_{t+1} = 2^{−(t+3)}α_t, telescoping and the τ_L formula all check. |
| Thm 2(3), lower bounds | **Hold** | The tagged contraction factor 3/(2L·C(d−L,q)) is correct. |
| Thm 2(3), upper bound | **Gap, repairable** | The described protocol needs an extra factor q = ⌈L/k⌉. See B4. |

## 2. Critical check: the fully interactive lower bound

I looked for the usual errors. None is present.

- **False independence across rounds.** Not assumed. User i's round-t message is governed by the ratio E_P[Q_{i,≤t}] / E_P[Q_{i,≤t−1}]. This is the exact posterior predictive given the whole blackboard, including i's own earlier messages. Arbitrary private memory R_i is integrated inside Q_{i,≤t}.
- **Independence across users.** Correct. For fixed u and j the pairs (X_i, R_i) are independent, so the transcript law is a product of per-user factors (the standard cut-and-paste property). Cross-user adaptivity enters only through the fixed argument z_{−i}.
- **Single-round contraction applied to a multi-round channel.** Not done. A naive proof would treat the conditional round-t channel as acting on a fresh sample. Here the conditioning event also has a J-dependent probability, and the proof pays for it through the separate term (α̃ − α). Both the numerator and denominator functionals are fixed, have ratio at most e^ε, and do not depend on the hidden suffix.
- **The hybrid is not induced by any data distribution.** True, and harmless. Round t uses P^{(≤m_t)} in both numerator and denominator, so the kernels normalise. The chain rule only needs a valid transcript law whose prefix Z^{(≤t)} depends on j_1..j_{m_t} alone, and that holds.
- **Order of expectation.** KL(Π̃‖Π) averages over prefixes drawn from Π̃. These are independent of the suffix (J_{m_{t−1}+1}, …, J_L) given the earlier indices, so Lemma 3.1 applies. The reverse KL direction would not work.
- **Privacy of prefixes.** Marginalising future messages correctly gives ratio at most e^ε for every Q_{i,≤t}. No compositional split of ε is assumed, so non-compositional protocols are covered.
- **Index bookkeeping.** k(⌈L/k⌉ − 1) ≤ L − 1 always holds, so J_L stays hidden.

**Numerical attack.** I enumerated full transcripts of 2-user protocols with 2 or 3 rounds, dependence on both users' histories, and history-dependent private budget splits.

- The product factorisation matched a brute-force sum over (x₁, x₂) to about 1e-17.
- No per-round KL bound was violated in seven configurations.
- These runs use small d (4–5), so they test the exact geometric-sum form of the bound rather than the d ≥ 4L form. Observed KL was under 1% of the bound, so they support the structure of the proof, not its constants.

**Presentation fixes:**

- State the privacy condition for reachable transcripts.
- Say how non-discrete message spaces are handled. Densities exist by pure LDP.

## 3. Errors and missing hypotheses

**B1. The tightness claim is false as written.** The table says n(k;L) = Θ̃(d^{⌈L/k⌉}/ε²) "up to poly(L) log d" for all k ≤ L ≤ d/4.

- The upper bound is C(d,q)·poly(L)·log d, and d^q/C(d,q) ≥ q!. For k = 1 and L = log₂ d, that is (log d)! = d^{Θ(log log d)}, which is not poly(L).
- Replacing d^q by a binomial is not enough. The paper's bounds use C(d,q) above and C(d−L,q) below. At k = 1, L = d/4 their ratio is 2^{Ω(d)} (2^{125} at d = 1024).
- *Repair:* state the bounds with binomials and restrict to ⌈L/k⌉·L = O(d log L), which covers L ≤ √d for every k. Keeping C(d−m_{t−1}, q) per round also fixes k = 1 for all L. Also state ε ≤ 1, since the blackboard bound carries e^{3ε}(e^ε−1)².

**B2. k = L.** The theorems assume k < L but the table claims k ≤ L. *Repair:* drop the restriction. With q = 1 every m_t = 0, the hybrid is P_0 in all rounds, and the proof goes through unchanged, giving Ω(L²(d−L)/ε²) sequentially. I checked Lemma 3.1 numerically for this case.

**B3. Theorem 1(4).** Lemma 3.4 needs δ ≤ ¼ min(ε,1)(1−e^{−ε}). The theorem assumes only δ ≤ (1−e^{−ε})/(100n).

- *Example:* ε = 0.001 and n = 10 allows δ ≈ 1.0e-6, but the lemma needs δ ≤ 2.5e-7.
- *Repair:* the failure occurs only when nε < 1/25. Any (ε,δ)-LDP channel moves TV by at most ε/2 + δ between inputs, so replacing every sample by a draw from P_0 changes the transcript by at most about 0.03. Success is then at most 1/6 + 0.03 < 2/3, and no such protocol exists.

**B4. Theorem 2(3) upper bound.** The protocol draws the size u_i uniformly from [s_t] before drawing B_i. At u = s_t = q, each candidate set gets only n_0/(q·C(d',q)) samples, where d' = d − b_{t−1}. The union bound needs about L² log C(d,q) ≈ L² q log(d/q) each. The total is O(L³ q log(d)·C(d,q)/ε²), not O(L³ log(dk)·C(d,q)/ε²).

- *Repair:* draw B_i uniformly from the union 𝓑_t, as in Theorem 1(1), and set u_i = |B_i|. The (r+1)-round corollary has q = 1 and is unaffected.

**B5. Missing accuracy caveat.** Hardness comes only from the last staircase step. The threshold 1/(8L²) is a 1/(2L) fraction of the total signal 1/(4L). For growing L, the paper should say that the separation is at accuracy 1/poly(L), not at constant relative accuracy.

## 4. Is the SCO theorem vacuous?

Not for fixed r, but it is weak.

| r | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| τ_{r+1} | 2.0e-3 | 2.0e-5 | 1.2e-7 | 3.7e-10 | 6.1e-13 |

- **Meaningful:** τ does not depend on d, so for constant r the d versus d² separation is a legitimate asymptotic statement.
- **Weak:** for r ≫ √(log d) the threshold is below every 1/poly(d). Theorem 2 therefore gives no ω(1)-round separation at polynomial accuracy for, say, r ≈ log d. The authors disclose this.
- **Contrived:** the loss is a convex wrapper around support identification. Its minimiser is (e_{j_1}, …, e_{j_L}), and the lower bound only decodes the last block. It should not be presented as settling round complexity for natural convex optimisation.

## 5. Does `verify.py` test the hard steps?

It runs and passes, but only weakly tests the lower bounds. I mutated it, and **all five mutations still pass**:

| Mutation | Result |
|---|---|
| Test 1 KL bound divided by 10 | passes |
| Test 2 blackboard bound divided by 500 | passes |
| Test 2 denominators replaced by constants 17.3 and 0.004 | passes |
| Test 2 hybrid truncated at the wrong level | passes |
| Test 3 excess-risk bound multiplied by 1.9 | passes |

- **The factorisation check is a tautology.** It asserts (a·b)·((c/a)(e/b)) = c·e, which holds for any a and b.
- **Cross-user adaptivity is never tested.** Round 2 depends only on the user's own earlier bit, and only the round-2 bound is checked.
- **Tests 1–3 run outside the hypotheses.** They use d = 5–7, where d ≥ 4L needs at least 8, 12 or 16.
- **Test 5 is not lower-bound evidence.** It shows that one particular k-round algorithm fails. It also samples from the known Fourier means rather than from raw data, with a normal approximation for large counts.

*Recommended replacements:* the exact top eigenvalue of the Lemma 3.1 quadratic form, and brute-force enumeration over all users' inputs for protocols with cross-user dependence.

## 6. Novelty

**Already known, and needs proper citation:**

- **Joseph–Mao–Roth, "Exponential Separations in LDP"** ([arXiv 1907.00813](https://arxiv.org/abs/1907.00813)). Proves a (k−1) versus k round separation for every k, via pointer chasing: Ω(ℓ/(e^ε k²)) versus Õ(k log ℓ/ε²). The submission mentions "pointer-chasing tasks" without naming this paper. That gap is **exponential**, while Cor 1.1 is only polynomial per extra round. The lower bound there is for sequential interactivity only.
- **Gopi et al., "Locally Private Hypothesis Selection"** ([arXiv 2002.09465](https://arxiv.org/abs/2002.09465)). Omitted. Gives a t-round tradeoff with exponent about 1 + 1/(2^t − 1) for a natural problem. Its matching lower bound is for a comparison-query model, not for all LDP protocols, so it does not pre-empt this work. It must be discussed.
- **Joshi–Misiakiewicz–Srebro** ([arXiv 2407.05622](https://arxiv.org/abs/2407.05622)). Omitted. The leap exponent (adaptive) and cover exponent (non-adaptive) give the two endpoints, d versus d^L, for staircase-type functions in statistical-query models. The d^{⌈L/k⌉} interpolation is a natural next step.
- **Acharya–Canonne–Sun–Tyagi** ([arXiv 2010.06562](https://arxiv.org/abs/2010.06562), Appendix A). Already extends information-constrained lower bounds to fully interactive protocols using the same per-user product factorisation. Step 1 of Section 3.4 is therefore standard, not a "key technical innovation".
- **Joseph–Mao–Neel–Roth** ([arXiv 1904.03564](https://arxiv.org/abs/1904.03564)). Converts compositional fully interactive protocols to sequential ones. It does not cover non-compositional protocols, which the direct argument here does. That advantage deserves a sentence.
- **Daniely–Feldman** ([arXiv 1809.09165](https://arxiv.org/abs/1809.09165)) and **Dagan–Feldman** ([arXiv 1911.04014](https://arxiv.org/abs/1911.04014), omitted). Both name multi-round lower bounds for halfspaces, decision lists or convex optimisation as open. **This submission does not resolve those questions.**

Duchi–Rogers and Edmonds–Nikolov–Ullman are relevant background (fully interactive estimation bounds and non-interactive characterisations respectively). I assessed these two from general knowledge and did not re-read them. I did not identify an overlapping result by Cormode–Maddock.

**Apparently new, to the extent my searches show:**

1. A k-round LDP sample-complexity tradeoff of order C(d, ⌈L/k⌉) for a recognised learning problem, with lower bounds against all k-round protocols.
2. The round-dependent truncation hybrid combined with the posterior-ratio contraction, which handles persistent samples and non-compositional pure LDP directly.
3. A separation of (r+1)-round sequential from r-round fully interactive LDP on such a problem.

I rate the novelty as **moderate and genuine**. The ingredients (Parseval over nested supports, progressive hybrids, per-user factorisation) are standard, and the combination is clean and useful. Absence of prior work is based on a limited search, not an exhaustive one.

## 7. Required changes

1. Correct the tightness claim (B1) and extend the lower bounds to k = L (B2).
2. Add the small-nε case to Theorem 1(4) (B3).
3. Fix the sampling step in Theorem 2(3) (B4).
4. Add the accuracy caveat (B5) and soften "PROVED (Full)", "natural SCO" and "key technical innovation".
5. Cite and compare with the omitted papers in Section 6.
6. Replace the tautological and loose checks in `verify.py`.
