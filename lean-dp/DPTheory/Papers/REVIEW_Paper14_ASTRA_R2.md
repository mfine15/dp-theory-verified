# Paper 14 · Round-2 Lean verification audit

**Verdict — MAJOR REVISION for full equivalence to the paper.** Round-1 P1.2 remains open for message spaces. All five named repairs are substantive. I found no mathematical regression in the documented finite-message results. The distinction matters because the paper explicitly includes countable and continuous messages in both models.

L refers to the current `Paper14_LDPHierarchy.lean` and T to `sources/prob16_book.tex`. The comparison uses the lower-bound scope of `REVIEW_Paper14_ASTRA.md`.

## Remaining scope gap

**P1.2 — Private tapes fixed, standard Borel messages still open.** T80, T86–110 and T320–323 admit standard Borel messages. L49–52 now disclose the restriction accurately. Both general contractions (L5364–5385, L6119–6136) and all three randomized conclusions (L5844, L6544, L7021) still require `[Fintype 𝒵] [DiscreteMeasurableSpace 𝒵]`. Even a single message drawn uniformly on [0,1] independently of the input satisfies pure privacy and falls outside these theorem signatures. This illustrates coverage only.

The restriction enters the proof at L2999, L3072, L3232–3258, L3319–3331, L4109 and L5407–5420. For a nonatomic first message, each singleton history has mass zero, so the positive-atom argument supplies no posterior control on a set of full measure. The general single-channel result at L2116 does not establish joint measurability of the clipped kernel in history and output. Closing P1.2 requires measurable history kernels, almost-everywhere conditional bounds and integrated chain rules, or a proved reduction preserving adaptivity, round count, privacy and limiting success. Quantizing the published transcript alone leaves subsequent decisions dependent on the original history.

## Round-1 fixes checked

- **P1.1 — Public randomness and independent estimator coins pass.** L4944–5019 exchange the finite target average with integration and select a seed attaining the prior-average threshold, then a coin value for that average. L5711, L6424 and L6608 take exactly this fixed-pair premise. The uniform corollaries remain at L5775, L6480 and L6955. The six wrappers at L5804/5844, L6505/6544 and L6981/7021 take per-seed privacy and per-target integrated success. The protocol sees only the public seed, while the estimator may also see independent coins. They assume measurability of the relevant success functions and prove integrability from probability bounds. No step requires one seed to succeed on every target (T423, T492).
- **Curator qualification.** The comment at L5797–5800 correctly requires privacy after fixing a curator tape. The independent estimator coin does not generate interactive messages. There is no separate reduction from T98's data-free private curator to this per-seed premise, nor an additional participant excluded from the sample count. Applications using that formulation still need the bridge.
- **P1.2 — Tape generality passes.** L3128–3154 use arbitrary user-specific probability measures on a measurable tape space and reuse the same tape each round. L3236–3289 establish measurability and push the product law through actual execution. Privacy remains full-transcript Hamming privacy. L3319–3336 factor compatibility events by user and mix over i.i.d. inputs. No finite tape or atomic tape law is required.
- **P1.3 — General family passes within the message scope.** L5025–5059 implement T311–319, including a full-support reference, normalized prefix laws, floor ρ allowing zero, and a spectral inequality for one fixed test function over each extension set. Full support cancels the reference in the inner sum. A source family extends harmlessly past L by holding the final law constant. Both propositions construct the hybrid, prove dependence through exactly the first `m_k` coordinates, and prove finite forward KL before real conversion. With `g = max(ρ, exp(−ε))`, the factors multiplying `exp(−ε)(exp ε−1)²` are `nκ/(2g)` and `knκ/(2αg)`, where α is 1 at k = L and g otherwise (T320–323). L5348, L5565, L6329 and L6381 use the base law, spectral hypotheses and participation bound. L5064–5101, L5691 and L6412 genuinely instantiate both proofs for staircases.
- **P2.1 — Sequential data law passes.** L4072–4096 retain adaptive disjoint batches and local privacy. L4245–4391 prove equality of measures between the product-input mixture of fixed-data executions and the constant-law sequential process. L4336–4389 isolate the unique active factor per user by pathwise disjointness and handle never-active users and dummy symbols. No fresh-data assumption is introduced.
- **P2.2 — Unbounded Bregman–KL passes.** L654–844 give T273–279 for positive measurable integrable densities. L699–703 handle an infinite right side in extended reals. In the finite branch L799 proves KL finiteness before the real identity and subtraction of the nonnegative normalizer divergence. The separately exported exact identity remains bounded, as documented.
- **P2.3–5 — Fourier and documentation pass.** L1739–1751 export the current-round binomial denominator and L1967 uses it to derive the uniform version (T230–235). L11–54 and L7085 onward correct the theorem numbering, delimit the excluded upper bound, separations and SCO results, and distinguish selected prints from the local gate.

## Regression checks

Let `D = choose(d − m_(k−1), q)` and `A = (exp ε − 1)²`. Packing and Pinsker give `2(2/3 − 1/6)² = 1/2`. Substitution gives `8L²D/(3A min(1,2exp(−ε)))` for sequential pure privacy and `8L²D/(3kAC)` for blackboard privacy, with `C = min(exp ε,4exp(−ε))` replaced by the sequential minimum at k = L. The factor k remains (T137–146). L6653–6692 average the simulation loss before charging nδ once, retaining 197/300 success. L6925–6951 weaken 2401/5000 to 2400/5000, giving exactly `8L²D/(25 sinh²(ε/2))` (T484–488). The strict risk threshold remains `1/(8L²)` throughout.

## Verification evidence

Ran the requested command with Lean 4.37.0 (commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`).

```sh
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper14_LDPHierarchy.lean
```

**Exit 0.** Zero errors, warnings, `sorry`, `admit`, custom axioms or disallowed dependencies. All 63 printed dependency sets contain exactly `propext`, `Classical.choice` and `Quot.sound`. Literal zero axiom dependencies would be inaccurate. L7165–7187 checked 588 local declarations, reporting zero unsafe and zero authored partial declarations. The sole partial companion was `BlackboardProtocol.execPrefix._unsafe_rec`. The gate exempts that suffix from its partial check and still checks dependencies. The source scan found no authored escape. No Lean file or Round-1 report was edited.

| Input | SHA-256 |
| --- | --- |
| Lean | `633db66735a8874a39f5a48c16cc91b64066e42b7c745ea387dcde8ebf5f7353` |
| Round 1 | `aac88a4727d9d9c30a5db0ec1319c6c89e4e7df57e581b983a4bbff5878f18ea` |
| TeX | `dad9b40516c6e7978dc9ca9d31b5d9842afe6c84125ef9661e75318e39e1e9ba` |
