# Referee report on continual turnstile distinct counting via nested online prediction

**Verdict — BREAKTHROUGH CONFIRMED (ACCEPT)**

I tried to falsify the fixed-position event-level theorem. I found no fatal counterexample or missing mathematical lemma. The strongest attack I found gives privacy loss above ε on a transcript with zero charges in the abstract accounting lemma. Its probability is tiny, and the proof explicitly controls this tail. The algorithm survives because it bounds a likelihood moment jointly with the realized charge and imposes caps even when accuracy fails.

My recommendation concerns the proof in the reviewed version. It does not certify publication priority, a floating-point implementation, or tightness for every δ in the upper-bound range. At fixed ε, inverse-polynomial δ and constant high success, the fourth-root exponent follows. The ε dependence also matches in the small-δ regime, up to logarithms. I would request the presentation changes below without conditioning acceptance on a new theorem.

I read all 203 lines of [SOLUTION.md](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-05/astra/SOLUTION.md) and 459 lines of [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-05/astra/verify.py). The reviewed SHA-256 digests are recorded at the end. My [independent attack program](/tmp/astra_ref_attack.py) and [run log](/tmp/astra_ref_attack.log) are temporary local artifacts.

## 1. Privacy attacks

### Can a changed event poison every future predictor? Lines 83–98, 154–160

Condition on the same sequence of light releases and censored learner emissions under the two inputs. The signs, reset times, block counts and cap decisions are then common. A predictor receives only its own slot shifts and maps determined by the transcript. In particular it never reads the parent state to implement a correction. The projection factor **can** differ between inputs. The map applied to its argument is identical, which is all the locality argument requires.

At depth j ≥ 2, trace both vectors backwards to the start of the current parent block. The parent was zeroed there, the child there or later. Thus an earlier change cannot survive in either vector except through the already fixed transcript. This remains true if an ancestor still remembers that event and emits a new correction today. For j = 1 the truth remembers the entire prefix and the root is charged over the entire horizon. Marking only the child containing the changed time would miss its sibling. Marking the parent covers both. At T = 1 there is only one root test.

For each mismatched slot, the absolute change in a discrepancy is at most B times the sum of two distances, each at most 2. Two slots give 8B, even after malicious signs or saturation of the projection. At the root one can improve this constant. Nothing in the proof needs that improvement. Laplace scale 8B/λ gives the two-sided density bound, integration gives the same bound on the null, and capped tests have identical unit mass at null. A single fixed-slot replacement can change two slots at the same time. It marks at most two children per depth, each with a shared cap M. Total cost ≤ 2MD. No factor equal to the number of slots enters.

### Does deterministic activation reveal an entire permutation? Lines 115–125

I attacked the case in which deleting one early event changes the order of many later promotions. Comparing numeric slots directly fails. Instead freeze a prefix, match every common assigned name, then pair remaining active slots with each other before using spares. At most two pairs can have different update histories. A slot assigned late had the all-zero **increment** history before assignment, even though its predictor may be nonzero. Hence this permutation can be applied retroactively to the whole prefix in the conditional calculation. It preserves every sum. It need not agree with the permutation chosen at a different prefix. Resetting on assignment or omitting spare slots from corrections would destroy this justification.

For one extra occurrence before or at rank w, the larger list crosses at rank w and the shorter, if it crosses, at rank w+1 of the larger. There are at most two exceptional jump times. After these, cumulative counts may disagree forever, while increments agree. An extra occurrence later costs one time. A sign replacement at the same name changes at most one jump. Two affected names therefore cost at most four times, including zero-valued promotions. A pair of unmatched names cannot add a time outside that union. Each time marks at most two child blocks at each depth. This gives 8MD even when the changed times land in different parents.

For the light tree, write ΔQ for the difference between neighboring light totals. Its absolute value is at most 2. An interval center changes by ΔQ at the right endpoint minus ΔQ just before the left, hence by at most 4. A nonzero change requires a change of ΔQ inside the interval. Such changes occur only among the first w+1 union occurrences per affected name. Each timestamp belongs to at most D completed nodes, giving 2(w+1)D. This works under replacement directly and includes replacing an update by a no-op. It gives no protection for shifting the rest of the stream by one time index.

### Can a million nulls leak the event? Lines 127–152

Yes, an individual null can leak information. Charging only the density ratios of non-null outputs would be wrong. This is a fresh censored Laplace test, with no reused secret noisy threshold. A textbook AboveThreshold guarantee for a binary answer would also leave the released real number unaccounted for. The paper instead analyzes the whole mixed distribution.

Here is my independent check. At a marked step write R = dQ/dP, ℓ = −log R, p = P(non-null), I = 1 on non-null. Since E(R−1) = 0 and R is constant on the sole null atom, its absolute deviation there contributes at most the integral of |R−1| elsewhere. Thus

\[
 E|1-R|\le 2p(e^\lambda-1),\qquad
 E\ell^2\le\lambda e^\lambda E|1-R|\le8p\lambda^2.
\]

The second inequality uses the derivative of log on the allowed interval. Both directions have common support. Expanding exp(−ℓ) with an upper bound on the remainder gives Eℓ ≤ Eℓ². Expanding exp(aℓ) gives an excess above 1 at most 16a²λ²p since a ≥ 1 and aλ ≤ 1/16. Multiplying by exp(−bI) subtracts at least

\[
 (1-e^{-b})e^{-a\lambda}p \ge bp/4=16a^2\lambda^2p,\qquad b=64a^2\lambda^2.
\]

This covers p = 0 and p = 1. At unmarked steps the laws agree. Iteration over the finite public schedule bounds the expectation of exp(a times total loss minus b times total charge) by 1. Since charge ≤ K on every path and bK ≤ aε/2, the forward bad tail is at most exp(−aε/2) = δ. Repeat with the inputs interchanged. There is no conditioning on success, averaging of a data-dependent budget, or need for independence between successive charges. Publishing the final clipped sums only post-processes this enlarged transcript.

**Attempted counterexample.** For the abstract lemma use ε = 1, δ = .01, K = 1, p = .0001 and q = p exp(λ). Stop after one hit. For 1,483,198 consecutive nulls the loss is 1.01000008 with no charge. The forward mass is about 3.82 × 10⁻⁶⁵ and its contribution to P(E) − exp(ε)Q(E) is about 3.80 × 10⁻⁶⁷. This falsifies a pathwise pure-privacy inference. It is a synthetic conditional experiment, not evidence that the actual learner attains that loss. The moment argument handles all events together.

**Adaptivity.** Fix the common supplier's coins. At an identical transcript prefix the next pair of updates and the marks through the present are determined. For each realized full transcript the one-position premise gives the same pathwise cap. Integrating out independent supplier coins preserves the inequality. The proof would fail if the two suppliers could diverge arbitrarily after the changed time. Ordinary fixed-stream privacy needs none of this extension.

## 2. Utility and causality attacks

**Representation, lines 65–79.** There are r covering starts per scale and H scales, giving a unit vector. The circular shift permutes coordinates of equal weight. Since N > 2T, the two presence predicates are correct even at −T and T. A maximal selected cell must have a mixed parent. A circular interval has two boundaries, so there are at most two selected cells per scale. The random origin gives alignment probability 1/r. Consequently the squared readout norm is \(H\sum r p_{r,s}^2\le H\sum p_{r,s}\le2H^2\). The coefficients are deterministic. No future counts enter the construction.

**Time order, lines 85–111.** At time t the leaf is zero after reset and shift. When test j starts, every earlier test in that round touched only indices above j numerically. The measured discrepancies therefore sum to the current truth. The projection after the test cannot change any discrepancy still to be measured. A chronological implementation needs only the public horizon, current update, past state and fresh coins. Every light node is released at its right endpoint. The partial final tree uses no padded observations. Prefix pairing in the proof never enters the algorithm.

**Potential.** A child starts at zero against a parent of norm at most one per slot. The parent cannot reset strictly inside the child block. Common shifts preserve distance. A shallower correction applies the same nonexpansive map to both vectors of each deeper pair, including when exactly one vector is projected. A deeper correction touches neither. For the tested pair, compare the projected child to its unchanged feasible parent. Summing the expansion on a good non-null gives decrease at least

\[
 2\eta |d_j|-n\eta^2\|v\|^2
 \ge A^2/(nB^2)=1/\varepsilon .
\]

This includes the truth at the root. The initial budget n allows at most floor(nε) hits, strictly below M. In particular a hypothetical first cap on the good event contradicts the preceding hits alone. Bad paths remain capped for privacy. This is the step that would break if corrections stopped at the tested level.

**Simultaneous error.** Pre-sample independent noises for every potential invocation, ignoring unused ones. There are at most 2TD draws. A union bound gives probability at most \(2TD e^{-L}=\beta\) for any exceedance. On the complement a released number has the right sign and error at most h, and a null hides at most A+2h. At most D light intervals telescope to Q. The two components partition the true count even at promotion. The bound is \(D(A+2h+h_0)\), omitting the light term for fixed names. Clipping cannot increase error.

### Recomputed exponents and lower bound

With \(s=\log(1/\delta)\), substitution gives
\[
 \lambda^{-1}=\varepsilon^{-1}\max(32s,16\sqrt{sK}).
\]
Fixed slots have \(K\le2D(n\varepsilon+2)\). Both the prediction threshold and the noise thus fit \(\widetilde O(\sqrt{n/\varepsilon}+1/\varepsilon)\). The arbitrary-name cost before balancing is, up to logarithms,
\[
 \sqrt{T/(w\varepsilon)}+\sqrt w/\varepsilon+1/\varepsilon.
\]
Balancing the first two gives \(w^2=T\varepsilon\). Rounding gives \(n\varepsilon\le\sqrt{T\varepsilon}\) and \(K\le D(10\sqrt{T\varepsilon}+20)\). When \(T\varepsilon\ge1\) the last term is dominated by \(T^{1/4}\varepsilon^{-3/4}\). Otherwise clipping gives T. A cube-root analysis would appear if one discarded T/w heavy names at unit cost each. The learner pays their square-root cost. For \(n=\lceil T^{1/3}\rceil\) it gives exponent 1/6 at fixed privacy.

I also checked lines 172–187 independently. The public insert-undo suffix has length 4km² and preserves strict validity along the entire k-event group path. Row differencing leaves error at most 2α. Orthogonality divides the squared error by k²m, giving at most 4α²/k² and at most 16α²/k² wrong bits. For each secret, apply group privacy to the same decoding event on both inputs before averaging. A correct bit within radius r becomes a wrong bit within radius r+1 on the flipped secret. The success upper bound at r = m/16 is at most \((e/8+e/100)/(15/16)<0.392\) for m ≥ 16. The power-of-two rounding and \(k\ge1/(2\varepsilon)\) give the stated rate. At small Tε the two-point argument gives \(j\ge T/2560\) and works at success .9. The manuscript's own lower bound requires δ ≤ ε/100. Do not extend its optimality claim to the entire upper-bound parameter box.

## 3. Literature and the strongest apparent obstruction

* [Jain, Kalemaj, Raskhodnikova, Sivakumar and Smith, Definitions 1.2–1.3, Theorem 1.6 and §4](https://arxiv.org/pdf/2306.06723) use simultaneous .99 accuracy and fixed-position no-op adjacency. Their event lower bound for maximum flippancy w is \(\Omega(\min\{\sqrt w/\varepsilon,T^{1/4}/\varepsilon^{3/4},T\})\) when δ = o(ε/T). Take w = T. The candidate covers .99 success and replacement directly. Its activity cutoff w has a different meaning. The known obstruction includes the ε exponent. Credit all five authors, conventionally JKRSS23.
* [Paper 8, definitions](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob10_book.tex:94), [two phases](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob10_book.tex:250), [core](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob10_book.tex:365), [private toggles](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob10_book.tex:817) and [quantitative map](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob10_book.tex:885) check out as comparisons. The public suffix restriction in the two-phase result leaves continual private updates open. Substituting (γ,η) = (1/2,0) into (γ+η)/(2γ+1) gives 1/4. The direct split has its own proof and does not rely on Paper 8's private activation or unary handoff. Its shared learning also bypasses the sufficient one-item unbiased-estimation route and the additive-counter deconvolution restrictions.
* [Henzinger, Sricharan and Steiner, Definition 5 and Theorem 7](https://arxiv.org/pdf/2408.11637) constrain distributions of observable outputs, including approximate output determination. The manuscript's observation that latent trajectories can differ is insufficient by itself. Different hidden states can have exactly the same output law. I give a direct check below. More generally, if this whole family satisfied their small-γ hypothesis, their reduction and item lower bound would contradict the independently derived utility and privacy guarantees in the corresponding parameter range.
* [Cohen and Lyu](https://proceedings.neurips.cc/paper_files/paper/2023/hash/c3fe2a07ec47b89c50e89706d2e23358-Abstract-Conference.html) are relevant precedent for interactive target charging. The particular inequalities needed here stand alone. [Cummings et al.](https://proceedings.mlr.press/v267/cummings25a.html) emphasize space. [Andersson, Jain and Sivakumar](https://arxiv.org/pdf/2601.02257) improve difference-stream factorization bounds involving flippancy. [Aamand, Chen and Silwal](https://arxiv.org/abs/2602.10360) allow multiplicative distortion. None of these results supplies the claimed worst-case purely additive fourth-root algorithm.
* I searched indexed arXiv results through the review date, 2026-12-16, including August–December searches for turnstile distinct counting, event privacy, and continual observation. [July's edit-neighbor paper](https://arxiv.org/abs/2607.20727) has different adjacency and pure-DP restrictions. [September's tight continual-counting lower bounds](https://arxiv.org/abs/2609.17650) and [the companion exposition](https://arxiv.org/abs/2609.28528) concern ordinary continual counting. [November's retroactivity separation](https://arxiv.org/abs/2611.39725) adds a deletion requirement. I found no indexed competing closure or incompatible lower bound. Search coverage, particularly for December, cannot establish priority.

### An observable witness for the fixed-universe learner

Use the threshold predicate, T = 2, n = 1, ε = 1. Compare (no-op, no-op) with (no-op, −u). Both presence trajectories are identically zero in the general model. Write C = A+h > 1 and S = 8B/λ. Condition on the first **clipped** answer lying strictly in (0,1), an event of positive common probability. It requires two opposite-tail releases because one alone has magnitude at least C. Thus the root received a correction of some sign σ and is still uncapped at time two since M = 2. Its shifted readout is \(\sigma r_z\) with
\[
 r_z=\langle v,U_zv\rangle/B,\qquad z\in\{0,-1\}.
\]
Here η = 1/B, so projection does not shrink the first correction. The second leaf resets. The two centers are \(\sigma r_z,-\sigma r_z\), both strictly inside the censoring interval. For the second clipped answer to lie in (0,1), again two opposite tails must sum into that interval. On one orientation their joint density is a common function of the two released values times \(\exp(2\sigma r_z/S)\), and on the other orientation the factor is its reciprocal. Swapping the two values preserves the integration domain up to orientation. The conditional probability is therefore a positive common constant times \(\cosh(2r_z/S)\), independent of σ. The readout is nonnegative, nonzero and not invariant under unit shift, so \(0\le r_{-1}<r_0\). The joint observable event distinguishes the laws even after clipping.

This witness rules out exact output determination for the fixed learner. It gives no useful uniform separation in total variation for the arbitrary-universe family. The witness is explanatory and unnecessary for the DP theorem.

## 4. Code review and adversarial evidence

The supplied suite exited 0 with assertions enabled. Lines 27–110 implement the calibration and weighted readout correctly, including H at powers of two. Lines 113–185 check the offline split and permutation for 44,920 comparisons. Lines 192–291 correctly replay the conditional state using signs alone, since magnitudes do not feed back. I reproduced 219 capped tests. Lines 294–382 include 195 conditional examples and one exceedance of the smaller .05 cutoff across ten runs. Lines 385–459 check reconstruction and negative controls. The formula-only ratio at \(2^{768}\) was \(1.8048076782\cdot10^{-5}\).

Limitations matter. The replay uses an artificial cap and arbitrary signs. The deterministic batch examples at lines 320 and 331 update many slots simultaneously, outside the single-event model. They exercise the more general potential calculation. The sampled utility check asserts a good noise path, which is not an implementation of unconditional sampling on failure. Binning can hide likelihood differences. The offline final pairing is fine for fixed streams and alone would not demonstrate adaptive causality. None of these diagnostics proves DP.

I wrote an independent NumPy implementation without importing the submitted verifier. It enumerates dyadic origins, works in rescaled Euclidean coordinates, maintains actual assignment order separately on each side, and compares centers directly without giving the learner a matching permutation. It tries null-only, alternating-sign, random and locally likelihood-maximizing histories. At the tested sizes the centers lie inside the threshold, so each released tail has a constant likelihood ratio throughout that tail. The script integrates the null exactly by the Laplace formula and chooses unfavorable light-release tails. It checks every parent-locality condition and both charge budgets. It also searches three-outcome laws with opposing extremal non-null likelihood ratios.

Run with the temporary environment using

    /tmp/astra_ref_env/bin/python /tmp/astra_ref_attack.py

The final cumulative output, including the extra JKRSS cases, was as follows.

| Diagnostic | Result |
|---|---:|
| Neighbor/history replays | 656 |
| Conditional centers checked | 99,184 |
| Capped tests | 17,765 |
| Uncapped nulls with unequal computed log masses | 1,334 |
| Maximum differing named jump times | 4 |
| Maximum observed fraction of charge budget | 0.25 |
| Maximum absolute center gap divided by 8B | 0.043783 |
| Largest selected forward loss divided by ε | 0.013200 rounded up |
| Feasible three-outcome moment trials | 49,089 |
| Violated assertions | 0 |

Counts of unequal floating-point null masses are diagnostics. The greedy search does not maximize future loss globally. These observations give no universal upper bound on transcript loss.

I used Paper 8's strict extra-insertion pair at T = 65, JKRSS's alternating insertion/deletion pair at T = 64 with the first insertion suppressed on one side, and an eight-name, five-query implementation of JKRSS Algorithm 4 at T = 88. I also used synchronized multi-item toggles, signed crossings, insertion-order changes and sign replacements. The calibrated fixed-learner stress runs were silent, with peak errors at most 8. This exposes how little a small simulation says about the asymptotic guarantee. With the margin and noise disabled and A = .25, the Paper 8 pair produced 76 and 53 corrections, and the two Algorithm 4 streams produced 200 and 193 across six levels. The program checked each potential before and after updates, the current-time telescoping identity, and per-block progress. **Only the deterministic inequalities are being tested in these modified runs.**

## 5. Requested edits and integrity

1. Put the small-δ and success qualifications next to the opening optimality claim. Explicitly credit the ε dependence of JKRSS Theorem 1.6.
2. Discuss observable output laws when invoking HSS. The example above can replace the latent-state intuition.
3. Label the synthetic batch tests as such. Keep a legal one-update toggle test with nontrivial corrections alongside them.

These are presentation and testing improvements. The fixed-position approximate-DP proof survives without them. The work gives no practical accuracy assurance at routine horizons and no pure-DP, item-level, or edit-neighbor theorem.

### Reviewed file hashes

Before and after review, SHA-256

    f41dc14501993092bcba4c8123862a537cbae56d6f7342539322695747f7c5ac  SOLUTION.md
    74fc8d9fe17705cec8b1e54d3bf8f8e12c0f6e3d1ba07f9fde649eb2f135f0a5  verify.py
