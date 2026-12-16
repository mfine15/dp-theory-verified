# Referee report: Open Problem #9 (streaming DP space bounds and pan-privacy)

**Verdict: MAJOR REVISION**

The main lower bound (Theorem 1) and the bucket-capping upper bound (Theorem 2) are correct. The reconstruction core of Theorem 4 is also correct once an intrusion-time alignment step is repaired.

Four things block acceptance:

1. **Theorem 5C is false as stated.** The algorithm is not (ε,δ)-pan-private, and its "exact path-independence" lemma is false. Explicit counterexamples are in §1.
2. **Theorem 4, Part 5 is not a pan-privacy separation.** The same bound, with the same proof, holds for every standard-DP algorithm.
3. **The F₀ bound Ω(√(d/ε)) is already published.** It is Lemma 3.9 of Balcer–Cheu–Joseph–Mao (SODA 2021), by the same block-duplication argument. The submission does not cite it.
4. **"Complete characterization", "sharp phase transition" and "tight" are unsupported.** No matching upper bound is given for any of them.

## Soundness table

| Result | Status | Comment |
|---|---|---|
| Lemma 1.1 (group privacy) | Holds | |
| **Theorem 1** (RS + log T = Ω(T/(εΔ²))) | **Holds** | Small slips only. For F₀ and 0<p<1 it is weaker than known non-private bounds (§2). |
| **Theorem 2** (bucket-capping) | **Holds** | Hashes by user ID, so sensitivity is C. Binary Median is claimed but not proved; easy fix. |
| **Theorem 3** (barrier) | Minor gap | The probability claim fails under pairwise independence. The "any black-box reduction" consequence is broader than what is proved. |
| Lemma 4.1 (Rademacher matrix) | Holds | |
| **Theorem 4, Parts 1–4** | **Fixable gap** | Neighbouring prefixes have different lengths, so the stated definition does not compare their states. Fix in §3.1. |
| **Theorem 4, Part 5** | Inequality holds after the same kind of fix; **separation claim false** | It is an output-DP bound. The claimed pure pan-private upper bound is also wrong as written. |
| **Theorem 5A** (median to thresholds) | Minor gap | Failure probability is O(β log n) per query, not β. Gives no separation. |
| **Theorem 5B** (Boyer–Moore) | **Holds** | The Executive Summary misstates the pure-DP case. Essentially the k=1 case of known Misra–Gries results. |
| **Theorem 5C** (pan-private Majority) | **FALSE** | Privacy violated by a factor of about 10² to 10⁶ relative to δ. |
| §6 table, F_p with p>2 | **False entry** | The R-pass bound Ω(d^{1−2/p}/α²) contradicts a known two-pass algorithm. |

---

## 1. Theorem 5C is false

### 1.1 The path-independence lemma fails
The proof claims L_t = {x ∈ σ_{1..t} : min_j C^{(t)}[j,h_j(x)] ≥ τ}. Monotonicity does not give this. An item is tested only when it arrives, while its cells keep growing afterwards through collisions with other items.

**Counterexample.** Take 0.48T copies of y, followed by 0.52T distinct light items. With w = 10 columns:
- at y's last arrival its cells are about 0.48T, below τ = 0.5T, so y is never inserted;
- at time T its cells are about 0.48T + 0.052T = 0.532T, above τ, so the right-hand set contains y.

I ran this with the `verify.py` noise and hash parameters and T four times larger. The identity failed in **50 of 50** runs. Test 5 missed it because it only uses randomly shuffled streams with an 0.8-majority item.

### 1.2 Attack A: state plus output
Definition 1.2 protects the pair (M_t, Y). The algorithm draws noise once, at initialization, and none at output.

- Let σ = yⁿ and σ′ = y^{n−1}u, with the intrusion at t = n−1.
- M_t has the same distribution in both cases, and it reveals the noise Z to an adversary who knows the prefix.
- Let E be the event that min_j(Z_{j,h_j(y)} + n−1) < τ ≤ min_j(Z_{j,h_j(y)} + n) and y ∈ L_n.
- Then Pr_{σ′}[E] = 0, while Pr_σ[E] = Φ((n−τ)/s)^r − Φ((n−1−τ)/s)^r, where s is the noise standard deviation (σ in the submission).

Privacy would require Pr_σ[E] ≤ δ. Exact values, using the `verify.py` parameter rule:

| ε | δ | n | Pr_σ[E] | Ratio to δ |
|---|---|---|---|---|
| 0.5 | 1e-4 | 1108 | 1.23e-2 | 123 |
| 0.5 | 1e-6 | 1680 | 9.4e-3 | 9.4e3 |
| 0.5 | 1e-9 | 2635 | 7.1e-3 | 7.1e6 |
| 0.1 | 1e-6 | 8394 | 1.9e-3 | 1.9e3 |

Monte Carlo at (0.5, 1e-4) with 40,000 trials gives 0.0127.

```python
from math import *
eps, delta = .5, 1e-4
r = ceil(log2(4*10000/delta)); s = sqrt(2*r)*sqrt(2*log(2.5/delta))/eps
T = ceil(5*s*sqrt(2*log(40*r/delta))); tau = T/2
F = lambda n: (.5*(1+erf((n-tau)/s/sqrt(2))))**r
print(max(F(n)-F(n-1) for n in range(int(tau), T)), "must be <=", delta)
```

### 1.3 Attack B: the state alone
Fresh output noise would not be enough, because the state itself leaks.

- Let σ = yⁿu and σ′ = yⁿu′, with the intrusion right after the last item.
- The bit 1[y ∈ L] was fixed by the cells *before* the last item. C^{(t)} shows them *after* it.
- Let E be the event that y ∈ L and min_j(C_j − 1[h_j(u′)=h_j(y)]) < τ, over y's cells.
- This is impossible under σ′. Under σ its probability is **1.2e-3** by Monte Carlo at δ = 1e-4, about 12 times too large.

The probability scales like 1/s, which is inverse-polylogarithmic in 1/δ, so shrinking δ makes the violation worse.

### 1.4 Stream length
The singleton step needs a *single* cell's noise to exceed 0.3T−1 with probability at most δ/4. That forces T = Ω(s√log(1/δ)), which is Θ(log^{1.5}(1/δ)/ε). The theorem claims O(log(T/δ)·√loglog(T/δ)/ε). Arguing over many rows at once may recover this, but the proof does not.

### 1.5 Possible repair (a sketch; I have not proved it)
1. In the first half, keep only a noisy Count-Min table and derive the heavy item's bucket signature from it.
2. In the second half, keep one noisy counter of signature matches. Store the matching item when that counter crosses a threshold.
3. The counter changes only when a match arrives, so the stored flag really is a function of the counter.
4. Add fresh noise at output.

Until something like this is proved, the claim to have "refuted" the Ω(1/δ)/poly(d) conjecture must be withdrawn.

---

## 2. Theorem 1 holds

**(a) User-level duplication: correct.**
- On a YES instance the g users (u\*,r) each hold L′ records. Deleting them gives a genuine 1-per-user stream at user-level distance exactly g.
- Accuracy is used only on σ_NO and σ_base. Privacy is used along a chain of substreams of σ, all of length at most T.
- The threshold works: σ_base has sum at most gW−2Δ−1, so an accurate output lies in E, while a NO instance outputs at least gW−Δ.
- W is computed exactly in log T bits per player.

**(b) Disjointness bound: no lost factor.**
- Gronemeier and Jayram give Ω(M/L′) *total* blackboard communication for unlimited rounds under the unique-intersection promise.
- The simulation costs 9RL′S + L′⌈log(T+1)⌉. Dividing by L′ gives M/L′² ≥ T/(2g·L′²) = Ω(T/(εΔ²)).
- The log T term is additive and correctly stated.
- A parameter grid over T from 10² to 10⁶ and ε from 0.001 to 0.3465 found no violation of L′ ≤ 4Δ/g, M ≥ T/(2g) or length ≤ T.

**(c) Constants: correct.** gδ ≤ (ln 2)/40 < 0.018 and e^{−gε} ≥ 2^{−1/2}, so the YES probability is at least 0.618 against 0.10.

**Corrections needed**
- The 9-fold repetition error is **0.081**, not "< 0.07" (Pr[Bin(9, 0.618) ≤ 3] = 0.0806). It is still below 1/4.
- Median: M ≥ T/(2g) does not carry over. Near Δ = T/10, M is only about T/(10g). The asymptotics survive. Also take n₀ = ⌊gW−2Δ−1⌋ when 2Δ is not an integer.
- The Ω(1/ε) term inside the "max" is a hypothesis of the theorem, not a conclusion. Cite it separately.
- The venues are wrong. Gronemeier is **STACS** 2009 and Jayram is **APPROX-RANDOM** 2009; neither is ICALP.

**Scope problems to disclose**
- **F₀ and F_p with 0<p<1 say nothing about privacy.** Non-private multi-pass Gap-Hamming bounds (Chakrabarti–Regev) already apply to 1-per-user streams. They give RS = Ω(min{T, T²/Δ²}), which dominates T/(εΔ²) whenever T ≥ 1/ε and Δ ≥ 1/(2ε). The new content is in Binary Sum, one-item frequency and Binary Median. §7 effectively concedes this, but the summary and tables do not.
- **The bound is for purely additive error.** With a constant multiplicative slack this reduction gives only a trivial bound. Epasto–Lyu–Manurangsi tolerate a (1±0.1) factor.

---

## 3. Theorem 4

### 3.1 Parts 1–4: correct after fixing the intrusion time
**Gap.** Definition 1.2 compares M_t(σ) with M_t(σ′) at the *same* t. The proof intrudes at t = |σ₁(x̃)|, which depends on the secret x̃. The stated (bm)-step group privacy therefore does not follow.

**Fix.**
- Give every block B_j a disjoint twin B′_j. When x̃_j = 0, insert m copies of each item of B′_j instead of nothing. Suffixes never touch the twins.
- All prefixes now have length bmd′, and flipping x̃_j is bm substitutions at fixed positions.
- The prefix contributes the constant bm^p·d′, and the bilinear term is unchanged.
- The cost is d → d/2, and the maximum frequency is still 2m. Part 4 also survives, since F_p ≤ d(2m)^p.

**Everything else checks out:**
- the bilinear identity and the differencing formula, including the 2^{p−1} term;
- Paley–Zygmund 3/16, and Hoeffding exp(−6.125d′) against the 3^{d′} union bound;
- the decoding chain 0.96 + 0.96 − 1 = 0.92, then ‖z̄−z‖₂ ≤ 8η, then d_H ≤ 16η²;
- 0.8415 · 15/16 = 0.789, against the DP cap of 0.597;
- the optimization over (b, m), and the conversion from F_p to ‖f‖_p giving d^{1/p−1/2}/ε;
- the remark on 85 copies (exact binomial tail 7.5e-4 < 1e-3).

**The R₁/R₂ correlation is genuinely resolved.** For fixed x̃, fresh suffix coins are independent of M. The bad-row fraction is controlled by Markov over M, with no independence assumed across rows. The decoder then tolerates arbitrary errors on 4% of rows. This is more careful than the corresponding step in Mir et al., Theorem 10.

### 3.2 Part 5 is not a separation
The event used is {A_suffix(M, σ₂) ≥ τ}, which is just {Y ≥ τ}. The internal state plays no role.

For any *standard* (ε,δ)-DP algorithm, compare the full streams i^{2m} and j^m i^m. They are at distance m, with norms 2m and 2^{1/p}m. The same calculation gives the same bound

Δ = Ω((2−2^{1/p})·min{log(1/β), log(ε/δ)}/ε).

The comparison "versus standard DP O(1/ε)" holds only for constant β. At equal β the Laplace mechanism has error Θ(log(1/β)/ε), so there is no gap. Setting β ≤ 1/d does not help, because standard DP also pays log d there.

Consequences:
- "Separations for **every p ≠ 1**" is false for ‖f‖_p with p ≥ 2.
- The "p = 2 phase transition" (polynomial versus logarithmic) is not established as a statement about pan-privacy.

Two further errors in this part:
- The proof compares M_m(σ₁^{(i)}) with M_0(∅), again at different times. Use j^m in place of the empty prefix; the threshold τ already allows for it.
- The Count-Min upper bound "initialized with Lap(1/ε) noise" is **not** pure pan-private under Definition 1.2. An adversary who knows the prefix reads the noise off M_t, after which Y is deterministic in the suffix. Fresh output noise is required, as Dwork et al. (2010) do.

### 3.3 Unsupported tightness claims
- **F₀ "tight up to polylogs against PMW".** No pan-private streaming algorithm with error Õ(√(d/ε)) is given or cited. PMW is an offline mechanism, and nothing shows how to maintain its state privately online. The published pan-private upper bound is O(√d/ε) (Dwork et al. 2010), leaving a √(1/ε) gap.
- **"Sharp phase transition at p = 1/2."** This is where the best (b, m) changes *within this lower-bound family*. Without upper bounds it is not a property of the problem. Test 4c only maximizes the same formula.
- **"Complete characterization."** No upper bounds are given for 0<p<1, for 1<p<2, or for general streams with p ≥ 2.

---

## 4. Theorems 2, 3, 5A, 5B and the §6 table

**Theorem 2 holds.**
- The hash is applied to the **user ID** u_t, not the value. All of a user's items hit one bucket, which lies in [0, C] on both neighbours. Sensitivity is at most C for every fixed h, so pure DP is exact.
- The Bellare–Rompel step is right: k ≤ C/8 gives (1/4 + 1/16)^{k/2} = (5/16)^{k/2}.
- Still needed:
  - For Binary Median, a proof. Use two bucket arrays (ones and zeros) at ε/2 each.
  - "mod P, then mod B" is only nearly uniform, so take P ≫ T.
  - "Strictly dominating" subsampling holds only for Δ ≪ εT, up to logs.

**Theorem 3 has a minor gap.**
- Pairwise independence at rate 10/g gives a miss probability of at most 1/10 by Chebyshev, not e^{−10}. The claimed 0.99 success therefore does not follow. Use full or O(1)-wise independence, or rate Θ(100/g).
- Add a polylog(T) floor to the space. Use O(log N) rows, or first hash IDs to poly(T), because the decoder searches over all user IDs.
- The theorem covers one problem: g users repeating *exactly* L′ times, against all-distinct streams. The "Consequence" speaks of *any* black-box reduction. Bucketing multiplicities dyadically appears to extend it to unequal multiplicities, but reductions in which both instances are off-promise are not addressed. State it as a barrier for this reduction template.

**Theorem 5A has a minor gap.**
- The binary search makes O(log n) adaptive queries from one state. Correct answers outside the ±Δ zone leave at most about 2 log n relevant thresholds, so failure is O(β log n) per query. Answering all q simultaneously needs β = O(1/(U log n)), not 1/(10U).
- The inherited log U and log\* U bounds already hold for a single median under *standard* DP (interior point), so this gives no pan-private separation.

**Theorem 5B holds.**
- The state space is a tree metric, and both edge types were checked by hand. Lipschitz 1 per update gives distance ≤ 2 for substitution and ≤ 1 for add/remove. The exhaustive test agrees.
- The Executive Summary claims T = O(log(1/δ)/ε), independent of d, for **both** pure and approximate DP. That is false for pure DP, which needs Ω(log d/ε) by packing. The theorem body states it correctly.

**§6 table, F_p with p>2.** The R-pass bound RS = Ω(d^{1−2/p}/α²) is false for R ≥ 2. Woodruff–Zhou (ICALP 2021) give a **two-pass** algorithm using Õ(d^{1−2/p}/α^{4/p}) bits, and 4/p < 2. The α^{−2} bound is one-pass only.

---

## 5. `verify.py`

It runs in about 2.5 s and all five suites pass. They do not detect any of the errors above.

| Test | What it actually establishes |
|---|---|
| 1 | Sound and exhaustive for T=6, d=4. |
| 2 | Sound sensitivity check. The cap C is a hand-tuned formula, not the theorem's. |
| 3 | Arithmetic of the constants. No F₀ check, and the F_p "check" only counts records. |
| 4 | The identity is checked properly. The decoder is tested only at d′=10 with 40d′ rows rather than 400d′. The p=1/2 check is circular. |
| 5 | Utility only, on favourable streams. Privacy is never tested, and the path-independence check passes only because of the stream chosen. |

Add the §1.1 and §1.2 counterexamples as regression tests. The file header also still describes a CountSketch algorithm that is no longer used.

---

## 6. Novelty

| Prior work | Overlap |
|---|---|
| **Balcer–Cheu–Joseph–Mao, SODA 2021** (arXiv 2004.09481), Lemmas 3.8–3.9 | **Pre-empts Theorem 4, Part 1.** Proves Ω(√(k/ε)) for (ε,δ) event-level, single-intrusion pan-private distinct elements by splitting each element into 1/ε copies, the same idea as the b-blocks. The submission has a milder δ condition (ε/20 against O(ε/n)) and a self-contained proof. **Not cited.** |
| **Mir–Muthukrishnan–Nikolov–Wright, PODS 2011** (arXiv 1009.1544), Thms 9–10, Cors 1–2 | Same template: intrude once, simulate suffixes, decode a ±1 matrix as a difference of two {0,1} queries. Gives Ω(√m) for inner product and F₀, with constant failure probability. Parts 2–4 extend it through the bilinear identity. The submission credits them only with "F₀ and heavy hitters". |
| **McGregor et al., FOCS 2010** | Two-party DP bounds of about √n for inner product and Hamming distance. Closely related to the bilinear reduction and should be cited. |
| **Dwork et al., ICS 2010** | Pan-privacy model, the O(√d/ε) F₀ algorithm, and the fresh-output-noise step missing from 5C. |
| **Epasto–Lyu–Manurangsi, ICML 2026** (arXiv 2602.12209) | First unconditional user-level space bounds, of the form Ω̃(kw/h²), by a different communication game. Their setting is **continual release on turnstile-type streams** at ε=0.5, δ=1/T², with multiplicative slack. Theorem 1 is one-shot, multi-pass, additive-only, with explicit ε. The results are **incomparable**, and the submission does not say so. |
| **Dinur–Stemmer–Woodruff–Zhou, EUROCRYPT 2023** | Conditional (cryptographic) separation. No overlap. |
| **Amin–Joseph–Mao, COLT 2020; Cheu–Ullman, STOC 2021** | Pan-private uniformity testing, selection and parity. No direct overlap. |
| **Chan et al. 2012; Lebeda–Tětek 2023** | Misra–Gries neighbour structure. Boyer–Moore is the k=1 case, so 5B is a clean special case rather than a new lemma. |

The review request also named "Dinur–Stemmer–Tsfadia (STOC 2023)" and "Blocki–Datta–et al." I could not match either to a relevant paper. The first is probably Dinur–Stemmer–Woodruff–Zhou. The nearest Blocki paper I found is Blocki–Grigorescu–Mukherjee–Zhou (APPROX/RANDOM 2023), which gives algorithms rather than space lower bounds.

**What appears to be new**
- **Theorem 1** for Binary Sum, one-item frequency and Binary Median: one-shot, multi-pass, with the 1/ε gain from g-fold duplication. I found no prior statement. The proof is short: promise disjointness plus group privacy.
- **Theorem 2**: simple, and I found no prior statement.
- **Theorem 4, Parts 2–4**: the F_p and ℓ_p extensions with their ε-dependence. A moderate extension of Mir et al.

These are the results of my searches, not a proof of absence.

---

## 7. Required changes

1. Withdraw or repair Theorem 5C, and remove the "refutes the conjecture" claim.
2. Remove Theorem 4, Part 5 as a separation, along with "every p ≠ 1" and the p=2 transition. Fix its upper bound.
3. Add the twin-block fix to Theorem 4, Parts 1–4.
4. Credit Balcer et al. for F₀ and Mir et al. for the method. Compare properly with Epasto et al.
5. Replace "complete", "sharp" and "tight" with "lower bound", or prove matching upper bounds.
6. State that Theorem 1 is privacy-driven only for Binary Sum, one-item frequency and Binary Median, and only for additive error.
7. Correct the p>2 table entry, the pure-DP Majority claim, the 0.07 constant, Theorem 3's sampling, 5A's failure probability, the Median proof in Theorem 2, and the two venues.

A paper built on Theorems 1 and 2 plus the repaired Theorem 4, Parts 2–4 would be sound. Whether it reaches the STOC/FOCS bar is doubtful given how short the Theorem 1 argument is and the remaining Δ-factor gap to Theorem 2. PODS is a more natural fit.

## Sources
- [Balcer–Cheu–Joseph–Mao](https://arxiv.org/abs/2004.09481)
- [Mir–Muthukrishnan–Nikolov–Wright](https://arxiv.org/abs/1009.1544)
- [Dwork et al., Pan-Private Streaming Algorithms](https://www.microsoft.com/en-us/research/wp-content/uploads/2010/01/panprivacy-ics.pdf)
- [Epasto–Lyu–Manurangsi](https://arxiv.org/abs/2602.12209)
- [Dinur–Stemmer–Woodruff–Zhou](https://arxiv.org/abs/2302.05707)
- [McGregor et al.](https://people.seas.harvard.edu/%7Esalil/research/2PartyDP-focs.pdf)
- [Amin–Joseph–Mao](https://arxiv.org/abs/1911.01452)
- [Cheu–Ullman](https://arxiv.org/abs/2009.08000)
- [Lebeda–Tětek](https://arxiv.org/abs/2301.02457)
- [Woodruff–Zhou](https://arxiv.org/abs/2105.03773)
- [Gronemeier](https://arxiv.org/abs/0902.1609)
- [Jayram](https://www.springerprofessional.de/hellinger-strikes-back-a-note-on-the-multi-party-information-com/3165816)
- [Blocki–Grigorescu–Mukherjee–Zhou](https://arxiv.org/abs/2210.03831)

Read in full text (relevant sections): Balcer et al., Mir et al., Dwork et al., Epasto et al., Lebeda–Tětek. The others were checked at abstract or search-result level. Chakrabarti–Regev and Chan et al. are cited from memory.
