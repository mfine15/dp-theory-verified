# Referee report: Open Problem #3 (minimal assumptions for central-DP query-release gaps)

**Verdict: MAJOR REVISION**

- **Theorem 1** (the headline oracle separation) is true, but its written proof is not correct. Lemma 1.2 contains a false step. I give a complete repair below, with better constants. Three smaller errors in the same proof are also fixable.
- **Theorem 2** is correct up to one sampling detail.
- **Theorem 3** is not proved as stated. Its hypothesis is imposed at the wrong block size. Read literally, the statement is equivalent to the general i.i.d.-hierarchical problem that Section 5 calls open. It is correct once the hypothesis is moved to the block size actually used.
- **Novelty** is narrower than claimed. The oracle technique of Theorem 1 is already in Nanashima (ITCS 2021, Thm 12), and the key prior hardness result (Kowalczyk–Malkin–Ullman–Wichs, CRYPTO 2018) is not cited.

## 1. Soundness table

| Claim | Status | Comment |
|---|---|---|
| Thm 1(1): no uniform OWFs relative to (P,H) | **Holds** | The inverter never needs to know H. Checked line by line (Section 2.1). |
| Thm 1(2): pure-DP feasibility, n = O(d²/(εα³)) | **Holds** | SmallDB. |
| Thm 1(2): parenthetical (ε,δ) bound Õ(d√log(1/δ)/(εα²)) | **Unsupported** | PMW gives √log\|X\| · log\|Q\| = **d^{3/2}**, not d. "Standard MW bounds" do not remove the √d. |
| Lemma 1.1 | **Holds** | |
| Lemma 1.2 (γ ≥ 1/10) | **Statement true, proof false** | Privacy is used on the bad event, where it is not assumed (Bug 1). Repaired: γ ≥ 0.97. |
| Claim A | **Gap, fixable** | "None of K_{d,s} \ D_{-i} has been revealed" is false across the n+1 runs of one block (Bug 2). |
| Claim B and independence over U | **Holds** | |
| Union bound over circuits | **Gap, fixable** | The count 2^{10 d^{c₂} log d} omits a factor c₂ (Bug 3). |
| Thm 1(3) overall | **Holds after the repairs** | |
| "Rigorously a Pessiland oracle" | **Claim true, justification wrong** | The exhibited language is trivial for the actual M_d (Bug 4). |
| Thm 2 | **Holds, with a small gap** | Truncating an expected-time sampler can bias it (Bug 5). δ = 2^{-d} is fine. |
| Thm 3, worst-case privacy | **Holds** | |
| Thm 3, accuracy as stated | **Not proved** | Stability is assumed at m₀ but used at m > m₀ (Bug 6). |
| Thm 3, with stability assumed at the block size m used | **Holds** | Minor constant issue in K. |
| Thm 3, Valiant–Vazirani extension | **Sketch only** | No proof of accuracy ≥ 1−β (Bug 7). |
| "Captures all known OWF-based constructions" | **Unsupported; false for the natural parameterisation** | Bug 8. |
| Prop 4 | **Holds for ε ≤ (d−1) ln 2** | The stated range ε < d−1 is false (Bug 9). |
| Prop 5, TV bound | **Holds w.h.p. / in expectation** | Not for "any two blocks". |
| Prop 5, error term O(d/m) | **False** | It is Θ(d log m / m) numerically (Bug 10). |

## 2. Theorem 1

### 2.1 Critical check: how is f^{P,H} inverted when P does not know H?

The argument is sound. Each step was checked.

1. **Low levels.** For d ≤ d₀ = O(log ℓ), the inverter reads the whole table of H_d (2^{5d} entries). The total is O((t q ℓ²)^{8/3}), which is polynomial.
2. **High levels.** For d > d₀, f^{P,H}(x) follows the trajectory of the truncated f̃(x) until it first queries a valid prefix. That trajectory is independent of H_{>d₀}, so adaptivity is harmless. The hit probability is at most t · Σ_{d>d₀} 2^{d/8−2d} ≤ 1/(4qℓ²).
3. **Inversion.** f̃ is computable in P^P given the polynomial-size table, so counting preimages by prefix is in PSPACE = P^P. P never has to answer questions about H.
4. **Almost all ℓ.** Markov, Borel–Cantelli and a countable union over (f, q) give inversion for all large ℓ. This rules out weak, distributional and i.o. uniform OWFs.

**Dataset versus hardcoding.** There is no contradiction between hardness and invertibility. The DP mechanism receives valid prefixes in its input, but only n keys per prefix. The other keys in K_{d,s} stay hidden (density 2^{-3d/2}), so all it learns is the n×L fingerprinting matrix. The hardness is information-theoretic given poly many queries. A uniform f has no source for a valid prefix except guessing.

*Nit:* a strict-time machine with fair coins cannot sample "exactly uniformly" from a set of arbitrary size. Allow error 2^{-ℓ}.

### 2.2 What the oracle does not rule out (must be stated)

**Auxiliary-input OWFs exist relative to this oracle.** Take auxiliary input a = (z, k₁, …, k_{4d}) and f_a(j) = (H_d(z,k₁,j), …, H_d(z,k_{4d},j)).

- f_a is uniformly computable.
- When z is a valid prefix and the k_i are valid keys, f_a is a random table with independent rows. Inverting it needs 2^{Ω(d)} queries, except on the ≈1/(4d+1) fraction of j with an all-zero row, and similar near-degenerate rows. So f_a is a weak OWF, and it amplifies.

The audit concedes that *non-uniform* OWFs exist, but not this. It matters because the dataset in a *worst-case* gap is itself an auxiliary input. The theorem therefore separates a worst-case notion from an average-case primitive. It says nothing about whether a worst-case gap implies **ai-OWFs**, which is the natural candidate for the minimal assumption. The natural stronger target is an oracle with a gap and no ai-OWFs (compare Wee 2006, Thm 2, a Pessiland oracle without ai-OWFs).

### 2.3 Bug 1 (serious, repairable): Lemma 1.2 uses DP where it is not assumed

The lemma assumes DP only on a set G of realizations with Pr[G] ≥ 1−γ. The proof then bounds E[Z_i(a*)] ≤ T + (L/2)(e^{ε'}/(200e^{ε'}n) + δ') over *all* realizations. Off G there is no privacy, and the missing term can be as large as Θ(γL), which dwarfs L/n.

*Counterexample to the displayed inequality.* Output a ≡ 1/2 on G (perfectly private) and a_j = W_{1,j} off G. Then E[Z₁] = γL/6. With n = 50, L = 2000, γ = 0.1, simulation gives 31.9 against the claimed bound 0.0185·L/n = 0.74.

`verify.py` does not catch this. It hard-codes the same inequality with no γ term in the upper bound.

**Repair (complete).** Replace the expectation argument with a high-probability one.

1. *Posterior identity.* Given W, the p_j are independent with p_j ~ Beta(1+S_j, 1+n−S_j), and a* depends only on W and coins. Hence
   E[Σ_i Z_i(a*) | W, a*] = (n/(n+2)) · Σ_j (a*_j − ½)(2W̄_j − 1).
2. *Lower bound.* If |a*_j − W̄_j| ≤ 0.1 for all j, this is at least (n/(n+2)) Σ_j [2(W̄_j−½)² − 0.2|W̄_j−½|]. Its expectation is at least (1/6 − 1/20)L ≈ 0.1167L for every n ≥ 1 (the k/n are uniform on {0,…,n}/n; checked exactly for n from 1 to 200).
3. *Concentration.* Two Hoeffding bounds, over W and over p given (W, a*), cost at most 0.01L each. The total failure probability is at most exp(−8·10⁻⁴ L/n²) + exp(−10⁻³L), which is negligible for the stated L. So whenever a* is accurate, Σ_i Z_i(a*) ≥ 0.09L except with negligible probability, and then some i has Z_i(a*) ≥ 0.09L/n > T = 0.0071L/n.
4. *Upper bound, on G only.* Pointwise DP on G, plus the unconditional Hoeffding bound for Z_i(a^{*(−i)}), gives
   Pr[G ∧ ∃i: Z_i(a*) > T] ≤ n(e^{ε'}/(200e^{ε'}n) + δ') ≤ 1/200 + 1/60 + o(1) < 0.022.
5. *Conclusion.* Pr[G](1 − 0.0416) ≤ 0.022 + o(1), so Pr[G] ≤ 0.023 and **γ ≥ 0.97**.

The factor 0.9 in the product bound can then be replaced by 0.03.

### 2.4 Bug 2 (repairable): self-block hits in Claim A

In B_≤ the proof says that when block s runs, nothing in K_{d,s} \ D^{(s)}_{-i} has been revealed. Run i = 0 takes k₁ as input, and k₁ ∈ K_{d,s} \ D^{(s)}_{-1} is a target in run i = 1. Conditioned on the history, the per-query bound 2^{-d} fails, so domination by a Binomial over *queries* does not follow.

**Repair.** Split hits into three classes: s < s', s > s', and s = s'. For s = s', use a *per-block* bound. Conditioned on the other blocks, each individual run up to its first hit is independent of K_{d,s} \ D_{-i}. A union bound over runs and copies gives Pr[block s is self-hit | earlier blocks] ≤ rQ_all·2^{-d}. The number of self-hit blocks is then dominated by a Binomial over blocks. With threshold r/3 per class, the bound is poly(d)^r · 2^{−rd/3}. Dividing by (τ')^r leaves 2^{−rd/12+O(r log d)}, which still beats 2^{O(r)}.

### 2.5 Bug 3 (repairable): circuit count

Size-S circuits number 2^{Θ(S log S)}, and log S = c₂ log d. So the count is about 2^{2c₂ d^{c₂} log d}, not 2^{10 d^{c₂} log d} for every c₂. The slack of 140 covers c₂ up to roughly 70, but not all polynomials. Set r := ⌈c₂ d^{c₂} log₂ d⌉. Also take a union over all n ≤ d^{c₁}, since n(d) need not be a monomial.

### 2.6 Bug 4 (repairable): the Pessiland justification

The audit's language L_bit asks whether some valid prefix starts with bit b, "for M_d = 1". The oracle has M_d = 2^{⌊d/8⌋} (up to rounding), so both answers are YES except with probability about 2^{1−M_d}. The language is trivial.

**Repair.** Use L = {v ∈ {0,1}^{⌊d/8⌋} : ∃ z, k with z starting with v and H_d(z,k,0^d) = 1}. A random v is in L with probability between about 0.63 and 0.87. A poly-time machine on input v hits a valid prefix with probability at most t·2^{−15d/8}, so it cannot do noticeably better than a constant guess.

## 3. Theorem 2

- **Is TV error 2^{-d} acceptable for privacy on all neighbours? Yes.** If TV(M(D), p_D) ≤ γ for *every* D and p_D is ε-DP, then M is (ε, (1+e^ε)γ)-DP. The bound is worst-case over D because the sampler's guarantee is. With γ = 2^{−2d} this gives δ ≤ 2^{−d} when 1 + e^ε ≤ 2^d, so state "for d large relative to ε".
- Score sensitivity, weight quantisation, normaliser, utility, S_D ∈ P^NP, relativised uniform generation with a Σ₂ᵖ oracle, and NP ⊆ BPP ⟹ Σ₂ᵖ ⊆ BPP all check out.
- **Bug 5.** "Truncate after 2E[time] and repeat" does not give TV 2^{−3d}. If running time correlates with the output, conditioning on halting early biases the sample by up to a constant, and repetition does not remove it. Use the Bellare–Goldreich–Petrank form directly: strict polynomial time, output ⊥ with constant probability, and exactly uniform conditioned on not ⊥.
- **Free strengthening to pure DP.** Every output has p_D(D̂) ≥ 2^{−B−dm}. Driving the TV error below 2^{−B−dm−2d} costs only polynomially many more repetitions and makes the error *multiplicative*. That gives **pure** ε-DP, so the theorem also covers gaps with δ = 0.
- *Nit:* the exact ceiling of 2^B·exp(·) should be replaced by a fixed deterministic rational approximation.

## 4. Theorem 3

**What holds.** Worst-case privacy is correct. One row changes one block, hence at most one histogram entry, whatever the inverter does off-distribution. Two bins at ε/2 each plus the threshold tail δ/4 suffice. The Impagliazzo–Luby step, the Bayes-symmetry argument and the bad-block count are also correct.

### 4.1 Bug 6 (serious): the hypothesis is at the wrong block size

Stability is assumed at m₀, but the mechanism uses blocks of size m = max(m₀, 8(ℓ+ln(8K/β))/α²). Collision-stability is **not** monotone in the block size: a heavy but *wrong* atom can disappear as the block grows.

*Counterexample.* Take **any** efficiently samplable family F = (G₀, G₁). Define F' as follows.
- With probability ½, θ' = ⊥, and P_⊥ is the one-sample marginal E_θ[P_θ]. This is samplable: draw a fresh θ for each row.
- With probability ½, θ' = θ ~ F.

For every single row x, the posterior mass of ⊥ is exactly ½. So F' is ½-collision-stable at m₀ = 1.

1. *The proof breaks.* Let F be the product-Bernoulli family of Prop 5. At the block size m actually used, the