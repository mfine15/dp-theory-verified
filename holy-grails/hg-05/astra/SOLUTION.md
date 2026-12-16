# Continual turnstile distinct counting via nested online prediction

## Verdict

I obtain a matching upper bound (tight in the small-\(\delta\), constant-success regime), subject to independent review of the proof below. For event-level approximate DP the worst-case additive exponent is **1/4**. My main step is a fixed-universe algorithm with simultaneous error
\[
  \widetilde O\left(\sqrt{n/\varepsilon}+1/\varepsilon\right).
\]
It works even for arbitrary signed jumps on one coordinate per step, as long as the queried counts stay in the specified range. For unit events over arbitrary universes I obtain
\[
  \boxed{\displaystyle
  \widetilde O\left(\min\{T,T^{1/4}\varepsilon^{-3/4}\}\right).}
\]
Here and below the tilde hides only logarithms of the horizon and inverse privacy and failure parameters. I give explicit calibrations, a self-contained reconstruction lower bound, and finite checks in [verify.py](verify.py). The checks are diagnostics. The proof is the basis for the claim. This is a research manuscript, with no external certification of correctness or priority.

**Idea.** For each item, encode the current count by a vector that moves by an isometry at each update. Maintain one predictor per item at each depth of a binary time tree. A noisy test compares the *aggregated* predictions at successive depths. A large discrepancy triggers a correction at the finer depth and **the same correction at every deeper depth**. This last operation prevents an ancestor's learning from destroying a descendant's potential bound. A fixed transcript makes all corrections public constants. Thus a change to an event can only affect the comparison at a given depth inside one parent interval per changed update. A privacy-loss argument charges the relatively few large releases in these intervals, including the cost of the many intervening nulls.

## Scope and literature checked on 2026-12-16

I searched the web and arXiv for continual turnstile distinct counting, event-level lower bounds, prefix parity and late-2026 updates. I found no indexed prior closure of this particular gap. Index coverage is imperfect.

* [Jain, Kalemaj, Raskhodnikova, Sivakumar and Smith, NeurIPS 2023](https://arxiv.org/abs/2306.06723) established the event-level \(\Omega(\min\{T,T^{1/4}\varepsilon^{-3/4}\})\) obstruction (including the \(\varepsilon^{-3/4}\) dependence, Theorem 1.6) and the flippancy-based bounds. Kalemaj is a coauthor. The lower bound here is known.
* [Henzinger, Sricharan and Steiner, RANDOM 2024](https://arxiv.org/abs/2408.11637) obtain tight item-level results and an event-level barrier for output-determined algorithms. The learner here reads the signed item updates, including those leaving presence unchanged, so its observable output distribution (not merely its latent state) depends on non-presence-changing updates rather than only the distinct-count sequence.
* [Cummings et al., ICML 2025](https://proceedings.mlr.press/v267/cummings25a.html) study space efficiency. [Andersson, Jain and Sivakumar, January 2026](https://arxiv.org/abs/2601.02257) improve accuracy via factorizations for difference streams. [Aamand, Chen and Silwal, ICLR 2026](https://arxiv.org/abs/2602.10360) allow multiplicative as well as additive error. [Andersson, Chaturvedi, Henzinger and Safavi, July 2026](https://arxiv.org/abs/2607.20727) study edit neighbors and related relations for counting. Their pure-DP lower bounds do not supply a cube-root lower bound for this problem.
* The privacy argument is related to [Cohen and Lyu’s target-charging technique, NeurIPS 2023](https://proceedings.neurips.cc/paper_files/paper/2023/hash/c3fe2a07ec47b89c50e89706d2e23358-Abstract-Conference.html). Section 5 proves the particular one-atom estimate used here from scratch. I claim no priority for charging non-null responses.
* I read the supplied [Paper 8](../../../lean-dp/sources/prob10_book.tex), in particular the two-phase theorem, fixed-universe equivalence and quantitative, multiphase and deconvolution appendices. Its core is a known universe of size \(\lceil T^{1/3}\rceil\). The bound here gives \(\widetilde O(T^{1/6})\) there at fixed privacy. It directly instantiates its quantitative reduction with \((\gamma,\eta)=(1/2,0)\) at fixed privacy. I give a separate deterministic reduction below, using symmetric spare slots, to keep the dependence on privacy explicit. The method learns across items and makes no unbiased one-item claim.

## 1. Statement and conventions

Time is public, \(T\ge1\) integral. Each position contains a no-op or a signed unit update of a name. Start at zero. Write \(c_t(u)\) for the signed prefix sum and \(m_t(u)\) for the number of updates to that name. Answer \(D_t=\sum_u f(c_t(u))\) for either \(f(c)={\bf1}_{c>0}\) or \({\bf1}_{c\ne0}\). Strict turnstile is the restriction to nonnegative counts. Neighbors differ in one position, including arbitrary replacement. This includes add/remove against a no-op. No time shift is allowed.

For \(0<\varepsilon\le1,\ 0<\delta\le1/2,\ 0<\beta<1\), the algorithm is causal and its full transcript satisfies
\(P(E)\le e^\varepsilon Q(E)+\delta\) in both orientations. Accuracy holds with probability at least \(1-\beta\) at **all** times. We use ideal real arithmetic and independent fresh continuous noise. No space or practical performance guarantee is intended.

Put
\[
 D=1+\lceil\log_2 T\rceil,\quad H=\lceil\log_2(2T+1)\rceil,
 \quad N=2^H,\quad B=2H,\quad L=\log(2TD/\beta).
\]
Unsubscripted \(D\) is the number of time-tree levels. Logs without a base are natural. In the arbitrary-universe algorithm set
\[
 w=\lceil\sqrt{T\varepsilon}\rceil,\qquad n=\lfloor T/w\rfloor.
\]
For the fixed-universe algorithm take the given \(n\ge1\), omit the light component, and use the fixed-universe choice of \(K\) below. In both cases set
\[
 M=\lceil n\varepsilon\rceil+1,\quad A=B\sqrt{n/\varepsilon},\quad
 \eta=\frac{A}{n B^2},\qquad
 K=\begin{cases}
  2MD &\text{fixed universe, one changed time, at most two changed slots},\\
  D(8M+2(w+1))&\text{arbitrary universe}.
 \end{cases}
\]
Calibrate using
\[
 a=2\log(1/\delta)/\varepsilon,\qquad
 \lambda=\min\{1/(16a),\sqrt{\varepsilon/(128aK)}\},\qquad
 h=8BL/\lambda,\qquad h_0=4L/\lambda.
\]
The explicit error bound is
\[
                 D(A+2h+h_0),                                      \tag{1}
\]
with \(h_0\) omitted on a fixed universe. Clip final answers to \([0,T]\) for unit streams, or \([0,n]\) for arbitrary jumps on a fixed universe.

## 2. A moving vector for an integer

We need unit vectors \(e_c\), a readout \(v\) with \(\|v\|\le B\), and orthogonal maps \(U_z\) satisfying
\[
 U_z e_c=e_{c+z},\qquad \langle v,e_c\rangle=f(c)\quad(-T\le c\le T).
\]
Here is an elementary construction. Work on the circle of \(N\) residues. Let \(F=[1,T]\) for the threshold, or \([1,N-1]\) for nonzero. Let \(I_{r,s}\) be the cyclic interval of length \(r\) starting at \(s\), for \(r=2^k,\ 0\le k<H\). Use inner product
\[
 \langle x,y\rangle=\sum_{r,s} x_{r,s}y_{r,s}/(Hr).
\]
Set \(e_c(r,s)={\bf1}_{c\bmod N\in I_{r,s}}\), and \((U_z x)(r,s)=x(r,s-z)\). There are exactly \(r\) starts containing a fixed point at scale \(r\), so the norm is one. Translations are isometries.

Take the complete dyadic partition tree starting at a uniformly random origin on the circle, recursively halving the ordered sequence of residues from that origin. Let \(p_{r,s}\) be the probability that \(I_{r,s}\) is a maximal tree cell contained in \(F\). The root is never contained. For each origin the selected cells partition \(F\) and at most two at each scale are selected. Indeed their parents meet both sides of the boundary, with at most two such parents and at most one selected child per parent. Also \(p_{r,s}\le1/r\) by alignment. Use the deterministic readout \(v(r,s)=Hr p_{r,s}\). Its evaluation is the expected number of selected cells covering the point, exactly the desired indicator. Its squared norm is at most \(H\sum_{r,s}p_{r,s}\le2H^2\). The random origin defines the coefficients only. Equivalently, if the interval is contained, \(r p_{r,s}\) is the fraction of its two possible parents that are not contained, counting both choices even at the top. Otherwise it is zero.

Write \(P\) for radial projection onto the closed unit ball. It is nonexpansive. Indeed \(\langle x-Px,z-Px\rangle\le0\) for all \(\|z\|\le1\) by Cauchy-Schwarz, and using this twice yields \(\|Px-Py\|^2\le\langle x-y,Px-Py\rangle\). In particular applying the same translation followed by projection to two states never increases their distance.

## 3. Fixed-universe learner

There are \(n\) slots and updates \(z_{t,i}\) to their counts, including zeros. The counts remain in \([-T,T]\). Use a binary tree on \(2^{D-1}\) time leaves, ignoring the padding after \(T\). Level 1 is the root and level \(D\) has singleton blocks. Level 0 is the true vector \(x_{0,i}=e_{c_t(i)}\). Each level \(j\ge1\) has a vector \(x_{j,i}\) per slot and one shared counter of non-null outputs for the current block. The following instructions define even the internal transcript, which we can afford to privatize.

1. Before processing time \(t\), reset all states and the counter at each level whose block starts now to zero. Update the truth and apply \(U_{z_{t,i}}\) to **every** predictor of slot \(i\). This includes inactive slots with zero increments.
2. Visit levels \(j=D,D-1,\ldots,1\), in that order. Form
   \[
       d_j=\sum_{i=1}^n \langle v,x_{j-1,i}-x_{j,i}\rangle .
   \]
   If the current block counter has reached \(M\), emit null (numeric value zero). Otherwise draw \(Y=d_j+\operatorname{Lap}(8B/\lambda)\), with density of a centered Laplace of scale \(s\) equal to \(e^{-|y|/s}/(2s)\). Emit null if \(|Y|<A+h\). In the other case emit \(Y\), increment this block counter, and for **every** slot and **every** level \(k\ge j\) perform
   \[
       x_{k,i}\leftarrow P(x_{k,i}+\eta\,\operatorname{sign}(Y)v).
                                                               \tag{2}
   \]
   Never correct level 0. Only the test at a level increments its counter.
3. Return the sum of the emitted numbers for this time, treating nulls as zero.

**Why the order matters.** Each discrepancy is measured on its pre-correction pair, since all earlier tests this step update only deeper states. Thus the discrepancies telescope to the true answer, as the singleton predictor is zero just before its test. Later corrections at shallower levels act jointly on both members of any already tested pair.

### Deterministic accuracy calculation

Suppose every used Laplace draw differs from its center by at most \(h\). Every non-null has the true discrepancy sign and \(|d_j|\ge A\). During a block at level \(j\), track
\[
       V_j=\sum_i\|x_{j-1,i}-x_{j,i}\|^2 .
\]
At its start this is at most \(n\), since the child is zero and each parent state has norm at most one. A parent block cannot restart strictly inside the child block. Rotations preserve the distances. Deeper corrections leave the pair alone. Shallower corrections apply the same map to both members, contracting distances weakly. A non-null at level \(j\) reduces the potential by at least
\[
   2\eta |d_j|-n\eta^2\|v\|^2
       \ \ge\ A^2/(nB^2)=1/\varepsilon ,
\]
by comparing the projection with the unchanged parent in the unit ball. This also covers \(j=1\) since the truth rotates by the same map. Consequently there are at most \(n\varepsilon<M\) non-nulls in any block, so the cap never intervenes on this event. A null has \(|d_j|\le A+2h\), and a released number has error at most \(h\). Telescoping gives the learner contribution in (1). The cap is unconditional in the algorithm, including on arbitrarily bad noise paths.

## 4. Arbitrary names via a deterministic split

For each item let the light contribution be \(q_t(u)={\bf1}_{m_t(u)<w}f(c_t(u))\). The rest is handled by the learner. Reserve all \(n=\lfloor T/w\rfloor\) slots from the outset. At the \(w\)-th occurrence of a name, assign it the next unused slot and feed a **single jump** equal to its current signed count, inclusive of this occurrence. Subsequently feed its ordinary updates. All other slot increments are zero. There are enough slots since each assigned item has spent \(w\) events. Unused slots have true count zero. They receive all predictor corrections (2) before assignment, and their predictors are never reset on assignment. Neither names nor assignment times are published. At every time the two true components sum to \(D_t\).

For the light component let \(Q_t=\sum_u q_t(u)\), \(Q_0=0\). For each completed dyadic interval \([l,r]\) of the time tree publish internally \(Q_r-Q_{l-1}+\operatorname{Lap}(4/\lambda)\), independently. Use the disjoint maximal completed dyadic intervals covering the prefix for its estimate. There are at most \(D\) of them, by binary expansion. Add this to the learner answer. There are at most \(TD\) light draws and \(TD\) learner draws. The Laplace tail at \(L\) scales is \(e^{-L}\), so a union bound, also valid for fresh draws used adaptively, gives simultaneous accuracy (1) with failure at most \(\beta\).

### Effect of a single replacement

This argument also handles no-ops, changes of sign, and assignments at the last time.

* At most two names change. For each changed name the union of occurrence times is the larger list when one occurrence is removed, or the common list for a sign change. Beyond its first \(w+1\) occurrences both light contributions stay zero. A change to the difference of the light paths occurs only on this list. Thus at most \(2(w+1)D\) dyadic nodes can have different sums, each by at most 4 from its two endpoints.
* For each changed name compare its jump sequence **by name**, with zeros before assignment. For a sign change it differs at most at the changed time or the initial jump. For one extra occurrence after the threshold only this occurrence changes. If the extra occurrence is among the first \(w\), the two threshold crossings can differ. The later one, if it exists, is the very next occurrence after the earlier crossing in the larger list. Beyond it all ordinary increments agree. If only one side crosses it has exactly \(w\) occurrences. Hence there are at most four times of differing named jumps altogether. This counts only the jump differences, even if the resulting counts differ forever.
* The slot numbers themselves can change extensively. At any prefix, pair slots for common assigned names, and pair the remaining slots arbitrarily, including unused ones. Unchanged names match. At most two pairs need involve changed names (after matching common names, one can pair unmatched active slots to each other first). For any pair with one unused slot or with two different names, the unmatched names have zero jumps on the opposite side up to this prefix. Thus discrepancies of paired increments can occur only at the named jump differences above. Any permutation of all slots commutes with the learner for a fixed transcript: initialization, shifts, projection and corrections are slotwise, and tests are sums. Pairing is for analysis only. It never needs to be computed online or disclosed.

## 5. Transcript privacy, including the nulls

First an elementary accounting lemma. Suppose at each step, conditional on the same past transcript, the next laws \(P_s,Q_s\) are identical or have log likelihood ratio \(\ell=\log(dP_s/dQ_s)\) bounded in absolute value by \(\lambda\). Use a predictable mark for steps that may differ, meaning it is fixed by the common history before drawing that output. At marked steps charge one for every output other than a single distinguished null atom. A step with no null charges one always. At unmarked steps charge zero. Suppose the total charge is at most \(K\) on **every** transcript. Then the calibration of Section 1 implies \((\varepsilon,\delta)\)-DP.

**Proof.** Work conditionally at a marked step under \(P_s\), with \(p=P_s(\text{non-null})\) and charge \(I\). All densities can use a common dominating measure including the atom. The contribution of the null to \(\mathbb E|1-e^{-\ell}|\) is the absolute difference of the null masses, at most the integral of the absolute density difference off the atom. Therefore
\[
 \mathbb E |1-e^{-\ell}|\le 2p(e^\lambda-1)\le4p\lambda,
 \qquad \mathbb E\ell^2\le\lambda e^\lambda\mathbb E|1-e^{-\ell}|\le8p\lambda^2.
\]
Here \(a\ge1\), \(a\lambda\le1/16\). For the absolute-value bound above use the mean value theorem on the exponential between zero and \(-\ell\). The inequalities \(e^x\le1+x+x^2\) for \(|x|\le1\) (sum the absolute Taylor remainder), and \(\mathbb E e^{-\ell}=1\), give
\[
 \mathbb E\ell\le\mathbb E\ell^2,\qquad
 \mathbb E e^{a\ell}\le1+16 a^2\lambda^2 p .
\]
Put \(b=64 a^2\lambda^2\le1/4\). Then
\[
 \mathbb E e^{a\ell-b I}
 \le 1+16a^2\lambda^2 p -(1-e^{-b})e^{-a\lambda}p\le1
\]
since \(1-e^{-b}\ge b/2\) and \(e^{-a\lambda}\ge1/2\). This holds trivially without a mark. Iterating conditional expectations for the product, the total log likelihood ratio \(\mathcal L\) satisfies
\[
 P(\mathcal L>\varepsilon)
 \le \exp(bK-a\varepsilon)
 \le \exp(-a\varepsilon/2)=\delta .
\]
Integrating on its complement gives the desired event inequality, and the argument works in reverse. This accounts for a sequence of nulls even if no charge is ultimately incurred on that realization. The one-atom condition matters. \(\square\)

**Applying the lemma.** Expose all light-node releases and all learner emissions, in a fixed order at each time. Condition on identical prefixes of this transcript, never on a good-noise event. Block counters, the cap decisions and the corrections (2) are then common. In particular a correction contains no unreported data-dependent gradient. For each slot a level's predictor is a deterministic function of the common transcript and that slot's increments since that level's reset. Iterating this observation, at level \(j\ge2\) both states of a tested pair depend only on increments since the start of the current level-\((j-1)\) block. For \(j=1\) use the whole horizon as the parent. There is no assumption that the past transcript is independent of the data.

For fixed slots, a changed time affects at most two slot histories. For arbitrary names use the prefix permutation argument of Section 4. In either case the absolute conditional difference of the test centers is at most \(2\cdot4B=8B\), using the unit balls and the readout norm. Laplace densities with common scale \(8B/\lambda\) thus have ratios in \([e^{-\lambda},e^\lambda]\) by the triangle inequality. Censoring to the common atom preserves these bounds by integration. A capped test is deterministically identical. The light-node bound follows identically from sensitivity 4 and its scale.

Mark a learner test if its parent block contains a differing named jump up through the present time (on fixed slots, a changed vector update). Otherwise the centers agree by locality. Each such differing time marks at most two child blocks per level, including the root convention. Each child block charges at most \(M\) times by its cap. With one changed fixed-slot time the total is at most \(2MD\). With four differing jump times it is at most \(8MD\). Mark each differing light-node center, charging one, for at most \(2(w+1)D\) more. These are precisely the budgets used above. The accounting lemma proves privacy of the enlarged transcript. The final answers are post-processing.

This argument also works for a common adaptive supplier of neighboring updates if at every fixed common transcript its two streams differ in at most one position along the path. Fix its coins. Marks use only prefixes, the named-jump and light bounds hold pathwise, and the noise at each invocation is fresh. This does not allow arbitrarily diverging future streams in the comparison. Ordinary fixed-stream DP already follows without this extension.

## 6. Rates and lower bound

Writing \(s=\log(1/\delta)\), the inverse privacy scale is
\[
 1/\lambda=\max\{32s/\varepsilon,16\sqrt{sK}/\varepsilon\}.
\]
At fixed universe size \(K\le2D(n\varepsilon+2)\), yielding the stated fixed-universe rate. For arbitrary names, \(n\varepsilon\le\sqrt{T\varepsilon}\), \(w\le\sqrt{T\varepsilon}+1\), hence \(K\le D(10\sqrt{T\varepsilon}+20)\). Also \(\sqrt{n/\varepsilon}\le T^{1/4}\varepsilon^{-3/4}\). When \(T\varepsilon\ge1\), the \(1/\varepsilon\) term is at most this fourth-root expression. When \(T\varepsilon<1\) use clipping. This proves the claimed upper bound.

### Self-contained version of the known lower exponent

Assume \(0<\varepsilon\le1,\ \delta\le\varepsilon/100\). For \(T\varepsilon\ge1280\) take \(k=\lfloor1/\varepsilon\rfloor\), and \(m\) the largest power of two at most \(\sqrt{T/(5k)}\), so \(m\ge16\). Use the sign matrix \(W\) obtained from \([1]\) by repeated doubling into block rows \([W,W]\) and \([W,-W]\). Direct multiplication gives \(W^\top W=mI\).

Take uniform secret bits \(b\in\{0,1\}^m\). There are \(k\) distinct names in each group \(i\). In \(km\) slots insert all names of groups with bit one, using no-ops for the others. For each row of \(W\), query both its plus and its minus subset \(S\) as follows. In \(km\) slots insert every name outside \(S\), padding the rest with no-ops, read the answer, then undo only these public insertions in \(km\) slots. These are strict streams even after toggling an arbitrary subset of secret insertions. Length is \(km+4km^2\le T\), with trailing no-ops if needed. The true answer is
\[
      k(m-|S|)+k\sum_{i\in S} b_i .
\]
Subtract the public offsets and difference the two answers per row to estimate \(kWb\) by \(y\) with error at most \(2\alpha\) per row on simultaneous success. Round \(W^\top y/(km)\) coordinatewise at \(1/2\). Before rounding the squared error is at most \(4\alpha^2/k^2\), so the Hamming loss \(R\) is at most \(16\alpha^2/k^2\). If \(\alpha\le k\sqrt m/16\), this is at most \(r=m/16\).

Flipping a bit changes \(k\) single events. Iterating the DP inequality gives parameters \((k\varepsilon,\delta_k)\) with \(\delta_k\le k e^{k\varepsilon}\delta\le e/100\). For each bit compare the event that the decoder is correct there and within distance \(r\) of the original secret against the flipped input. In the flipped experiment the same event implies an error there and distance at most \(r+1\) from the flipped secret. Average over secrets (flipping preserves uniformity) and sum over bits to obtain
\[
 (m-r)\Pr(R\le r)\le e\,\mathbb E[R{\bf1}_{R\le r+1}]+m\delta_k
 \le e(r+1)+me/100 .
\]
For \(m\ge16\) this gives probability less than \(2/3\). Thus uniform success at least \(2/3\) requires error greater than \(k\sqrt m/16=\Omega(T^{1/4}\varepsilon^{-3/4})\), using \(k\ge1/(2\varepsilon)\) and \(m>\sqrt{T/(5k)}/2\).

For completeness at success \(9/10\) and \(T\varepsilon<1280\), compare all no-ops to \(j=\min(k,T)\) different single insertions. Error strictly less than \(j/2\) would distinguish them at the final time with \(0.9\le0.1e+e/100\), impossible. Here \(j\ge T/2560\). This gives a uniform lower bound up to constants for the clipped expression at that success level. The principal fixed-privacy exponent already follows from the large-horizon argument. No item-level guarantee was invoked.

## 7. Finite verification

Run `python3 verify.py` from this directory. The standard-library suite passed synchronously with exit code 0. It checks the cyclic feature map, bound calibration over a grid, both presence rules, 44,920 exhaustive two-name comparisons up to length four over all activity thresholds, permutation alignment, and common-history replay with arbitrary signs and 219 capped tests. It checks all conditional centers even on replay paths with bad noise, the contraction and progress inequalities, 195 binary moment examples, censored Laplace bins, and strict Hadamard streams of dimensions 16, 32 and 64 (including deterministic worst-case row errors attaining the squared-error bound under adversarial tie-breaking). Negative controls include failing to project, omitting joint corrections, ignoring null leakage, using literal slot indices and publishing assignment.

The ten small sampled runs use \(\beta=10^{-5}\) for the good-path check. In one run the maximum standardized noise exceeded the smaller cutoff at \(\beta=.05\). This is an allowed tail event, not an observed violation of the final error bound. At these tiny horizons the rigorous threshold is so conservative that the sampled learner can stay silent. Separate deterministic stress tests (labeled synthetic multi-slot batches alongside a legal single-update toggle stream) set noise and its margin to zero and lower the discrepancy threshold to exercise updates at multiple levels. They check the potential inequality, carry **no** privacy claim and are separate from the calibrated mechanism. A formula-only check at \(T=2^{768},\varepsilon=1,\delta=1/T,\beta=.05\) gives (1) divided by \(T^{1/3}\) about \(1.805\cdot10^{-5}\). No stream that large was generated. None of the finite checks substitutes for the uniform privacy argument.

## 8. Audit and limitations

* The threshold uses a strict inequality for a null. A tie releases the noisy value. The block cap is larger than the deterministic good-path bound. Capped records cost no privacy if deterministic, even on a history that has negligible probability.
* At \(T=1\) the root is itself a singleton. At \(w=1\) the light part is identically zero. A zero jump, a negative count and a jump followed by deletion need no exceptional logic. The cyclic embedding uses \(N>2T\), so a negative count cannot alias a positive count in the target range.
* Positions and tree blocks are public. Slot assignments, jump times, norms, raw tests and correction directions other than the signs already emitted are never separately released. Revealing assignment times or resetting predictors at activation would invalidate the proof. Replacing a whole item's history can mark many blocks. There is no conflict with item-level lower bounds.
* The learner is causal even at a partially filled last block. Its high-dimensional states and constants can make its numerical bound vacuous for modest horizons. This is an asymptotic, information-theoretic result. The Python floating-point code is for verification, not a production DP sampler.
* The lower bound concerns unrestricted universes. On a given smaller universe the fixed-universe upper bound also has a reconstruction obstruction when enough time is available: the construction uses \(km\) names and \(O(km^2)\) slots. At constant privacy the core can take \(m\) of order \(T^{1/3}\), giving the matching sixth-root exponent there.
* What remains beyond this argument includes optimal logarithmic factors, efficient small-space implementations and the pure-DP event-level optimum. The proof does not settle unbiased one-item estimation, edit-neighbor privacy or stronger adversarial models. For the stated approximate-DP fixed-position problem I see no remaining polynomial exponent gap.

