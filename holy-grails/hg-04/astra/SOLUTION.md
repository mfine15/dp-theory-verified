# A many-call barrier for extracting OT by adaptive reveals

**Verdict, 16 December 2026.** The unrestricted implication from sub-square-root error to OT remains unresolved here. I obtain a restricted black-box impossibility theorem at every fixed exponent above \(1/4\). It rules out a universal compiler even for **random OT directly**, as well as an approximate weak erasure channel (AWEC), in the model below. Section 7 also removes the delivery feedback restriction for direct bit OT with any constant number of extra Bob bits. Key agreement at this scale was already known.

The main step is an information contraction argument. Given an erased receiver's view, a fictitious honest receiver observes noisy projections of slices of the Boolean cube. The KL contraction coefficient for the entire vector of observations is bounded by the **largest** single-row coefficient. This permits any polynomial number of calls, arbitrary joint Boolean or string outputs, and some interactive discussion. Simply estimating each row within a small error would give no such conclusion for a parity, a hash, or a discontinuous decoder.

## Position relative to the sources

I checked arXiv full texts, publication records, web searches including IACR ePrint and 2026-specific searches, and the supplied [Paper 2 source](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob17_book.tex). These are the strongest relevant results I could verify in that search. Search coverage cannot certify the absence of a later manuscript.

* [Goyal, Khurana, Mironov, Pandey and Sahai, ICALP 2016](https://drops.dagstuhl.de/storage/00lipics/lipics-vol055-icalp2016/LIPIcs.ICALP.2016.29/LIPIcs.ICALP.2016.29.pdf) concern optimal accuracy and overwhelming agreement for Boolean XOR and related functionalities. Neither fractional exponent comes from that result.
* [Haitner, Mazor, Silbak and Tsfadia, STOC 2022, Theorem 4.12 and footnotes 30–31](https://arxiv.org/pdf/2108.07664#page=36) give key agreement even for privacy against an external observer, with success at least \(c e^{c\varepsilon}\mu/\sqrt n\) at radius \(\mu\ge\log n\), including the stated extension to \(\delta=1/n^2\) and average accuracy. At constant privacy and constant success, pad the radius to at least \(\log n\). This already covers \(o(\sqrt n)\) under those hypotheses. Their [introduction, footnote 4](https://arxiv.org/pdf/2108.07664#page=5) distinguishes the McGregor et al. 2010 \(\sqrt n/(e^\varepsilon\log n)\) bound with approximate privacy from their stronger small-constant pure-privacy bound. One should specify the privacy regime.
* [Haitner, Mazor, Silbak, Tsfadia and Yan, Theorem 5.3 and Corollary 5.4](https://arxiv.org/pdf/2502.15629#page=21), [CRYPTO 2025 publication record](https://cris.haifa.ac.il/en/publications/computationally-differentially-private-inner-product-protocols-im/), give OT for sign inner product with success \(0.999\), \(\ell\le c_2 e^{-c_1\varepsilon}n^{1/6}\), \(\varepsilon\le\log^{0.9}n,\ \delta\le1/(3n)\). The full version and proceedings have different titles.
* [Arora, Chung, Li and Tan, arXiv:2304.07239v3](https://arxiv.org/abs/2304.07239) was **withdrawn**. The withdrawal describes a missing probability comparison. Also, insufficiency of KA for building CDP would be a different direction.
* Paper 2 states the \(1/4\) improvement, proves a Fejér lower bound for single-bit distinguishing, and in its last appendix gives a single-call barrier with independent mask, truthful delivery branch, and prescribed inner-product output. Its own asymmetric witness provides OT via private leakage. These are OT-method limitations. I found no KA impossibility of the kind suggested in the question. I treat the manuscript as supplied work, without claiming external publication or relying on its compiler proof.

## 1. Statement

Take security parameter \(n\), any fixed \(\varepsilon>0\), and a fixed \(0<g<1/4\). Write \(L=\lceil n^{1/4+g}\rceil\). Use efficiently specified parameters throughout, for example rational exponents. A proposed compiler receives \(t=\mathrm{poly}(n)\) independent calls to the **same** uniform-input channel. In each call Alice has \(X,U\) and Bob has \(Y,z\), with independent uniform length-\(n\) inputs and Bob's designated estimate \(z\). Both sets of views are private on every adjacent input pair. Only the advertised interface and bounds are given. The compiler must work for all such channels with accuracy at least \(0.999\) at radius \(L\). The honest algorithms are the same on the two oracles below. They may compute on the returned data. They receive no oracle identifier, implementation, or auxiliary setup. Sampling in advance also covers starting successive fresh rows on demand up to a public polynomial cap \(t=\mathrm{poly}(n)\), where starting each fresh row is a public tree event (so the transcript \(\tau\) determines the number \(t'(\tau)\le t\) of started rows).

Here is the communication model. Use a public binary decision tree, including public randomness. A node, its address and its type are determined by the public history. Allow the following moves in **any interleaving**.

1. Alice reveals an \(X\) coordinate.
2. Bob sends a sign or bit at a \(Y\) address. In branch 0 he sends that coordinate through an independent binary symmetric channel of publicly known, efficiently sampled dyadic crossover \(p_0=a/2^k\) (integer \(0\le a\le 2^k\), precision \(k=\mathrm{poly}(n)\)), including \(p_0=0\). The noise bits themselves form a private tape presampled independently of the calls and other coins. Equivalently, for a dyadic threshold sampler one may retain its underlying fair bits, sampling uniformly in the appropriate threshold interval (\([0,a)\) or \([a,2^k)\)) when reconstructing the tape. In branch 1 he can send **anything** computed from his entire view and the history. Use each address at most once per direction. Public repetitions can be copied locally.
3. Alice sends up to \(s\) additional arbitrary bits, Bob up to \(b\) additional bits. In branch 0, Bob's outgoing messages may depend on the history, \(Y\) and private tapes, **but must ignore \(z\)**. His final decoder may use everything. In branch 1 there is no such restriction. Count private scheduling information here too. At most \(s_0\) of Alice's extra bits can occur before the last coordinate operation. Use \(s_0=s\) if uncertain. No condition is imposed on the order or number of rounds beyond these bounds.

At each leaf, at most \(h\) positions in each started row have neither coordinate revealed; unstarted rows (when rows are started on demand up to cap \(t\)) are never accessed by either party and are omitted from the simulations and distance bounds below. Revealing both is allowed. All bounds hold syntactically, including for forced bit histories, which can be ensured by public checks. Outputs may be **arbitrary efficient functions of full views**, including private coins, joint across all rows. Bob's branch is the choice or erasure indicator. For the theorem it suffices to study the two conditional experiments with a fixed external choice, or a fresh independent fair branch. Alice does not receive the choice.

Let \(F\) be a target string held by Alice, generated by the same rule in both branches. Use an efficient equality test or a fixed numeric tolerance, with polynomial-length outputs. Write

* \(\alpha\) for the failure probability of the honest branch-0 decoder on the **broad** channel below,
* \(p\) for the advantage of an explicit Alice test between branches on the **narrow** channel, using absolute difference of acceptance probabilities,
* \(q\) for the success probability of an explicit semi-honest Bob predictor of \(F\) in branch 1 on the **narrow** channel.

For equality of strings, or numeric prediction with the **same** tolerance as honest decoding, the following holds.

**Theorem.** Suppose \(s+1=O(n^a)\), \(s_0+1=O(n^{a_0})\), \(0\le a_0\le a\), \(2^b=O(n^\beta)\), \(np_0+h=O(\sqrt n)\), with nonnegative exponents. If
\[
             3(a+\beta)+a_0 <4g ,
\]
there are two pure \(\varepsilon\)-DP, bounded-fair-coin PPT uniform-input channels of the advertised accuracy with the same interface, and PPT attacks satisfying
\[
                        p+q\ \ge\ 1-\alpha-o(1).                 \tag{1}
\]
The two channels work for every compiler with these bounds. They can depend on the exponents; the \(o(1)\) term and the threshold for large \(n\) depend on the fixed \(\varepsilon>0\), the exponents, and the compiler's big-\(O\) constants. The predictor uses the public algorithms of the compiler, with no advice about conditional distributions. The theorem holds for sign inner product and separately for ordinary bit inner product. For honest Alice algorithms ignoring \(U\) entirely, with the attacker still receiving \(U\), the sufficient condition improves to \(a+\beta<2g\). This last variant allows arbitrary interleaving too.

For example, without extra Bob bits, one may interleave \(n^{g-\xi}\) arbitrary Alice bits for any \(0<\xi<g\), or send \(n^{4g/3-\xi}\) after the reveals. The number of calls has no fixed polynomial degree limit. Even with \(s=b=0\), arbitrary nonlinear extraction from polynomially many adaptively selected partial revelations is covered.

**Consequences.** For random OT take \(F\) to be the sender's first random bit. Honest correctness would make \(\alpha\) negligible, sender-view choice hiding makes \(p\) negligible, and receiver security requires \(q\le1/2+\mathrm{negl}(n)\). These contradict (1). The same attack applies to chosen-message OT with independent fair sender inputs. For AWEC take the honest radius for the predictor, which is stronger than allowing \(1000\) times that radius. In particular any uniform constant targets summing to \(\alpha+p+q<1\) fail. For a binary weak erasure channel use the *actual* prediction probability \(q\), not twice the bias. No amplification assumption enters. Correctness is tested on one oracle and privacy on the other. This gives a counterexample to **universality**. It does not assert that every compiler fails on the very same single oracle.

## 2. Two private oracles

Internally use bits. Write \(C\) for the number of matches for signs (encode signs by bits), or \(\sum X_iY_i\) for bits. A noisy count \(w=C+E\) yields \(z=2w-n\) for signs and \(z=w\) for bits. Alice receives \(U\), an independent randomized response to each \(Y_i\) with agreement probability \((1+\rho)/2\), \(0<\rho\le1/4\), independent of count noise given the inputs. Choose dyadic \(\rho\asymp n^{-u}\), small enough that \((1+\rho)/(1-\rho)\le e^\varepsilon\). We choose \(u\) later. The following ideal noise laws simplify the analysis:
\[
 M=2\lceil\sqrt n\rceil,\quad H=\lfloor L^2/128\rfloor,\quad
 E_{\rm narrow}=\mathrm{Bin}(M,1/2)-M/2,\qquad
 \Pr[E_{\rm broad}=j]\ \propto\ (H/(H+1))^{j^2},\quad j\in\mathbb Z .
\]
Use sufficiently large \(n\). The broad exponent \(\lambda=\ln(1+1/H)\) lies between \(1/(2H)\) and \(1/H\). For integer \(r>0\), shifting the nonnegative half-line by \(r\) gives \(\Pr[|E_{\rm broad}|\ge r]\le2e^{-\lambda r^2}\). At \(r=\lfloor L/2\rfloor+1\) this is at most \(2e^{-16}\). For narrow noise Hoeffding gives \(2e^{-L^2/(2M)}=o(1)\). Thus both have strict accuracy slack.

Here and below the bounded-variable estimate used is \(\Pr[\sum D_j\ge x]\le\exp(-2x^2/\sum c_j^2)\) for conditionally centered increments of conditional range length at most \(c_j\). Indeed the second derivative of the conditional log moment-generating function is a tilted variance, at most \(c_j^2/4\) by comparison to the midpoint. Integrating twice, multiplying conditional bounds, and optimizing the exponential Markov bound proves it.

**Exact pure privacy and finite implementation.** The ideal count laws alone need not be pure DP. For broad noise truncate and renormalize on \([-n,n]\). On common count support \([-2n,3n]\) mix each count law with the uniform law with weight \(2^{-\lceil n^{1/4}\rceil}\). Round the resulting probabilities to multiples of \(2^{-n^2}\) by flooring and assigning leftover units to the first entries in fixed order. The total change from the ideals is negligible. These are polynomial-size rational computations (common denominators for the broad weights divide \((H+1)^{n^2}\) before normalization), followed by an \(n^2\)-coin draw.

Here are details on likelihood ratios. In the narrow case at adjacent offsets \(j,j+1\) the ratio in one direction is \((M/2-j)/(M/2+j+1)\). In the broad case it is \(e^{-\lambda(2j+1)}\). For a sufficiently small fixed \(c>0\) both directions are at most \(e^{\varepsilon/2}\) when both offsets have magnitude at most \(cM\) or \(cH\), respectively. Else both masses are \(e^{-\Omega_\varepsilon(M)}\) or \(e^{-\Omega_\varepsilon(H)}\) or zero by the tail bounds, including support boundaries. The common uniform floor dominates these latter masses and the rounding error by a factor tending to infinity. Thus the final ratios are at most \(e^\varepsilon\) for large \(n\). Neighboring inputs change \(C\) by at most one. Alice sees only \(X,U\), and Bob only \(Y,z\), so there is no composition loss between parties. Finite prefixes are immaterial to the asymptotic theorem. The oracle's internal coins are private, as for a randomized functionality. We analyze the ideal laws, extending algorithms by a default on invalid data. Coupling polynomially many real calls incurs negligible error. No conditional probability is divided by that error.


## 3. Contraction lemmas

All divergences are in nats. Write \(D(Q\|P)=\sum q\ln(q/p)\), \(0\ln0=0\). For a kernel \(K\) and fixed reference \(P\), a contraction bound \(\theta\) means
\[
                 D(QK\|PK)\le\theta D(Q\|P)\quad(Q\ll P).
\]
We use elementary KL facts. Nonnegativity follows from \(\ln x\le x-1\). Expanding the log of a joint density gives the chain rule, and discarding a coordinate therefore decreases divergence. Mixing pairs of distributions with the same weights also decreases average divergence by discarding the mixing label. For total variation, project to the event where \(q>p\). Binary divergence as a function of its first probability has curvature \(1/[x(1-x)]\ge4\) and vanishing derivative at equality, so \(\mathrm{TV}\le\sqrt{D/2}\). Also \(D\le\chi^2=\sum(q-p)^2/p\) by the log bound. All applications have finite input alphabets. The countable noise outputs can equivalently be treated by finite partitions and limits.

**Product rule.** For independent reference coordinates and independent kernels the maximum of the component bounds works. Under an arbitrary input law \(Q\), write \(I_j,O_j\) for input and output. Chain the output divergence. Its \(j\)-th term is at most \(\theta\) times the expected divergence of \(I_j\mid O_{<j}\) from \(P_j\). This last expectation is bounded by the analogous one given \(I_{<j}\) by mixing. Sum and use the input chain rule. Independent unused input coordinates can be discarded. Repeated observations of the **same** input need separate analysis. We group all trials for one coordinate or row into a single output below.

**Small binary signal.** For uniform or biased input \(U_i\), suppose the output \(Y_i'\) is sampled from the posterior under a fixed prior \(\pi\) on \(Y_i\) and a randomized response \(U_i\) of bias \(\rho\). Write \(v=\pi(1)\). The two possible probabilities of output 1 are \(v(1\pm\rho)/(1\pm\rho(2v-1))\). Each is at least \(v/2\), each complement at least \((1-v)/2\), and their difference is at most \(5\rho v(1-v)\). Thus if the input probability changes by \(d\), the output divergence is at most \(100\rho^2 v(1-v)d^2\) by the binary chi-square formula, at most \(13\rho^2\) times the input divergence. Deterministic priors give zero. This argument also applies if the input reference is biased differently from the one defining the posterior.

**Noisy shift lemma.** Let \(W\) be an integer function of a finite input of law \(P\) with \(Z=W-\mathbb E_P W\) satisfying \(\mathbb E_P e^{Z^2/B}\le2\). Given that input, output \(W+E_{\rm broad}\). If \(H\ge16B\), a contraction bound is \(600B/H\).

*Proof.* Write \(K_w\) for the broad law shifted by \(w\) and \(R=PK\). Symmetry and completing the square on the integer lattice give
\[
 D(K_w\|K_v)=\lambda(w-v)^2,\qquad
 1+\chi^2(K_w\|K_v)=e^{2\lambda(w-v)^2}.
\]
The shifted center \(2w-v\) is still integral. Write \(r=dQ/dP,\ d=D(Q\|P)\). Nonnegativity relative to the tilt proportional to \(e^{Z^2/B}P\) gives \(\mathbb E_Q Z^2\le B(d+\ln 2)\). For \(d\ge1/2\), mixing pairs with independent inputs from \(Q,P\) gives divergence at most \(2B(d+2\ln2)/H\le10Bd/H\).

Suppose \(d<1/2\). Split off the set \(J=\{\ln r>2+Z^2/(4B)\}\). Since \(r\ln r-r+1\) is nonnegative with mean \(d\), \(m=Q(J)\le d\) and \(\mathbb E_Q[Z^2 1_J]\le4Bd\). The weighted divergence contribution of this part relative to \(R\) is at most \(10Bd/H\) by the same independent coupling. For the rest put \(f=r1_{J^c}\). We have
\[
 \mathbb E_P (f-1)^2/(f+1)\le2d.
\]
Indeed \((r-1)^2/(r+1)\le 2(\sqrt r-1)^2\le2(r\ln r-r+1)\), the last inequality following from \(x\ln x-x+1\ge0\) at \(x=\sqrt r\). On \(J\) the replacement left side is 1 and the right side still suffices.

Set \(u=Z^2/B\), \(v\) its independent reference copy. Convexity of reciprocal gives \(\chi^2(K_W\|R)\le\mathbb E_{W'}[e^{2\lambda(W-W')^2}-1]\). Using \(f+1\le9e^{u/4}\), \(e^x-1\le xe^x\), and \(4B/H\le1/4\), we have
\[
 \mathbb E_P[(f+1)\chi^2(K_W\|R)]
 \le (36B/H)\mathbb E[(u+v)e^{(u+v)/2}]
 \le144B/H ,
\]
since \(w e^{w/2}\le e^w\) for \(w\ge0\). The unnormalized centered output measure is \(\mathbb E_P[(f-1)(K_W-R)]\). Apply weighted Cauchy–Schwarz at each output, divide by \(R\), and sum. Its squared norm is at most \(2d\cdot144B/H\). Normalizing the good part and weighting its divergence by \(1-m\) costs \(1/(1-m)\le2\). The sum is at most \((576+10)Bd/H\), as claimed. \(\square\)

**Slices.** Fix the narrow receiver's \(Y,z\) and a subset of revealed \(X\)'s with values, treating the subset as fixed. For signs the unknown match bits and the \(M\) narrow noise bits together form a uniform slice of fixed Hamming weight. For bits use the unknown \(X_i\)'s at \(Y_i=1\) and the \(M\) noise bits. Unknown \(X_i\)'s at \(Y_i=0\) are independent fair bits outside the slice. These statements follow directly by conditioning independent fair bits on their sum.

For any fixed \(Y'\) differing from \(Y\) on at most \(D_*\) unknown positions in that row, \(W=C(X,Y')\) is a constant plus a linear statistic of at most \(M+D_*\) exceptional bits. Subtract the fixed slice sum. Noise bits have coefficient \(-1\), sign mismatches at changed positions give coefficient \(-2\) on the original match bit plus a constant, and in the bit case deleted and added coordinates have coefficients \(-1,+1\). All other coefficients vanish. Reveal only the exceptional bits. The Doob increment has conditional range at most 4, since changing a sampled slice bit changes the expected remaining statistic by at most 2 (the absolute average of remaining coefficients, including zeros), in addition to its own coefficient. A last forced bit causes no issue. Thus
\[
 \Pr[|W-\mathbb EW|\ge x]\le2 e^{-x^2/(8(M+D_*))},
 \qquad B=32(M+D_*).
\]
Integration of the tail gives \(\mathbb E e^{(W-\mathbb EW)^2/B}\le1+2/3<2\). Independent rows now permit the product rule even when the desired string mixes all rows.


**Repeated trials on one input.** We need \(N\) independent fictitious receivers conditional on the same Alice data. For their \(N\) candidate \(Y_i'\)'s, let \(P_+,P_-\) be the single-sample posterior output laws for the two values of \(U_i\). The binary calculation gives \(\chi^2(P_\pm\|P_\mp)\le25\rho^2\). For product observations, \(1+\chi^2\) multiplies by expansion of the defining sum. Hence in either direction the \(N\)-fold chi-square is at most \(50N\rho^2\) if \(25N\rho^2\le1\). Relative to any reference mixture of the two product laws the squared density difference summed with reciprocal mixture weights is bounded by the larger directional chi-square, by convexity. Changing the mixing probability by \(d\) therefore costs output KL at most \(50N\rho^2 d^2\), giving contraction \(25N\rho^2\).

For \(N\) shifts of independent broad noises on the same row use the noisy shift proof with \(W\in\mathbb Z^N\), squared Euclidean norms throughout and \(B\) replaced by \(NB\). The two shift identities multiply for \(1+\chi^2\) and add for KL, the norm inequality \(\|Z-Z'\|^2\le2(\|Z\|^2+\|Z'\|^2)\) suffices everywhere, and convexity gives
\[
 \mathbb E\exp(\|Z\|^2/(NB))\le N^{-1}\sum_j\mathbb E\exp(Z_j^2/B)\le2 .
\]
This handles different candidate \(Y'\)'s on the same \(X\) without presuming independence of their shifts.

## 4. Two tests Alice can perform

Write \(\tau\) for the public history including the full transcript. Use a small slack \(\eta=1/n\), \(N=\lceil 2^b\ln n\rceil\) (increase to an integer upper bound using \(\lceil\log_2 n\rceil\) instead). Set
\[
 k=np_0,\quad J=\lceil 6k+\ln(tN/\eta)\rceil,\quad
 x=\left\lceil\sqrt{2n((s_0+1)\ln2+\ln(2t/\eta))}\right\rceil .
\]
Use conservative integer upper bounds, e.g. base-two logs rounded up in place of natural logs. Assume \(t\ge1\). In the variant where honest Alice ignores \(U\), use 0 in place of \(s_0\) in \(x\).

**Detector.** Let \(t'(\tau)\le t\) be the number of rows started along \(\tau\). In each started row let \(S\) be the addresses at which Bob sent coordinate messages, \(\hat y_i\) their reported values, and \(d\) their Hamming distance from true \(Y_S\). In sign encoding compute
\[
                T=\sum_{i\in S}\mathrm{sign}(U_i)\mathrm{sign}(\hat y_i).
\]
Here sign encoding maps bits to \(2v-1\). Flag if any started row has \(T<\rho(|S|-2J)-x\). In either branch, except with probability \(\eta\), all the \(T\)'s differ from \(\rho(|S|-2d)\) by at most \(x\). To see this, condition on everything except the response noise in \(U\), including \(X,Y,z\) and private tapes. Force each length-\(s_0\) string for Alice's first \(s_0\) extra bits, stopping just before the \((s_0+1)\)-th Alice extra bit (or at the leaf if the path has \(m<s_0\) extra Alice bits) and retaining the coordinate history. The resulting addresses and reports are fixed, including adaptive decisions by Bob. Taking the first \(\min(m,s_0)\) extra Alice bits of the actual path (padded to length \(s_0\) only when the full path has \(m<s_0\) extra Alice bits) reproduces the exact coordinate history of the actual path, because syntactically no coordinate operation can follow the \((s_0+1)\)-th Alice extra bit. Apply the bounded-variable estimate and union bound over at most \(2^{s_0}\) paths and at most \(t\) rows. If Alice ignores \(U\), the actual history is already fixed. Empty rows contribute no fluctuation.

In branch 0, the number of corruptions in the entire presampled row is at most \(J\) simultaneously across all \(t\) rows except with probability \(\eta\). Indeed for independent bits of summed means at most \(3k\), the exponential moment at 1 is at most \(\exp((e-1)3k)\le e^{6k}\), and use a union bound. Hence the flag probability is at most \(2\eta\). In branch 1, outside a set of probability \(\eta\), no flag implies \(d\le D_0=J+\lceil x/\rho\rceil\) in every started row. Call a branch-1 view with these distance bounds **good**. Goodness depends only on Bob and the transcript.

**Fictitious receiver test.** Given Alice's complete local data \(A\) (inputs, response leakage and coins) and the transcript, repeat the following experiment \(N\) times independently conditional on \(A,\tau\), running only over the \(t'(\tau)\) started rows (unstarted rows are never accessed by either party and are ignored). All simulations use the honest branch-0 algorithm.

1. Sample \(Y'\) on the \(t'(\tau)\) started rows from the product prior updated with \(U\) and just the reported \(Y\) coordinates as independent crossover-\(p_0\) observations. At each address multiply the uniform prior by the two applicable likelihoods and normalize. At unreported addresses use only \(U\). In the variant ignoring \(U\), omit it from this update and from \(A\) for this test. Generate a compatible honest crossover tape (reported positions are forced given \(Y'\), others fresh). Generate independent remaining receiver coins.
2. Form the **broad** noisy counts on the \(t'(\tau)\) started rows using the actual \(X\) and \(Y'\). Feed these, \(Y'\) and the sampled coins to the receiver, replaying the public path. Accept the trial if all its extra Bob bits agree. Coordinate messages already agree.
3. Use the first accepted receiver's output as the candidate guess. Declare failure if none accept or the guess misses \(F(A,\tau)\). Additionally declare failure if **any** of the \(N\) sampled arrays differs from the reported \(Y\) coordinates in more than \(J\) places in some started row. This last test can be done before computing scores.

The Alice distinguisher accepts on no flag and success of this test. The additional distance rejection costs at most \(\eta\) under any \(A,\tau\) in the simulation. Each reported address has posterior mismatch probability at most \(\frac{5p_0}{3+2p_0}\le\frac{5}{3}p_0\) (valid for all \(p_0\in[0,1]\)), by the prior odds bound \((1+\rho)/(1-\rho)\le5/3\) and Bayes' formula, so the summed mismatch mean in any started row is at most \(\frac{5}{3}k\le 3k\). Use the exponential moment above over at most \(tN\) started rows. This works also at \(p_0=0\).

On branch 0 of the **broad** experiment, the unfiltered first accepted trial is exactly a sample from Bob's posterior given \(A,\tau\), conditional on at least one acceptance. Indeed after fixing Alice, public coins and path, the coordinate constraints factor by address, and the remaining extra-bit constraints are exactly the rejection condition. Alice's own responses are fixed on that path. The expected probability of no acceptance is at most \(2^b/(N+1)\). For fixed Alice and public randomness, group leaves by a padded string of Bob extra bits. If these bits are forced, the probability of each compatible path is its coordinate likelihood \(w_\tau\) under honest generation conditional on Alice. These weights sum to at most 1 per group because the forced tree is a probability experiment. The actual probability is \(w_\tau r_\tau\), with \(r_\tau\) the rejection sampler's per-trial acceptance rate. Sum \(w_\tau r_\tau(1-r_\tau)^N\), using \(r(1-r)^N\le1/(N+1)\). This reasoning allows extra bits before, during or after the coordinate messages.

Thus on broad branch 0 Alice accepts with probability at least
\[
                  1-\alpha-3\eta-2^b/(N+1).
\]



By the branch-0 communication restriction in Section 1, the **entire** branch-0 Alice view is identically distributed on the two ideal channels. Thus the same acceptance bound holds on narrow branch 0. Subtract \(p\) to reach narrow branch 1, and subtract \(\eta\) for good views. If outgoing branch-0 bits use \(z\), the same proof spends the additional difference in acceptance probabilities on the two branch-0 experiments. There is no general reason for this difference to be small. For instance, after revealing an entire \(X\) row Bob can test its noise magnitude and announce one bit. This is why the restriction is part of the theorem.

## 5. Turning the test into Bob's predictor

Work on narrow branch 1. Let \(V\) contain public randomness and Bob's **initial** data \(Y,z\) and full private tapes. With \(V,\tau\) fixed, consider a reference \(P_{V,\tau}\) for Alice. Start with Alice conditional on \(V\) only, then impose precisely the publicly revealed \(X\) values as if the addresses were fixed. Use independent slices and fair bits as in Section 3, independent \(U\) from the true \(Y\), and independent Alice coins. In the variant ignoring \(U\), discard it. Positive-probability real paths have nonempty slices.

The real conditional law \(Q_{V,\tau}\) equals this reference further conditioned on the extra Alice bits agreeing along the path. Write \(c_{V,\tau}\) for their joint conditional probability. In particular
\[
  \mathbb E_{V,\tau}D(Q_{V,\tau}\|P_{V,\tau})
   =\mathbb E\ln(1/c_{V,\tau})\le s\ln 2 .                       \tag{2}
\]
To prove it, for fixed \(V\) force a padded string of Alice extra bits. The probability of a compatible leaf is the reference likelihood of the revealed \(X\) values under the initial law given \(V\). Summing those likelihoods over all leaves and strings gives at most \(2^s\). The real likelihood is the reference likelihood times \(c_{V,\tau}\), because all of Bob's actions are fixed given the path and \(V\). Therefore \(\mathbb E[1/c_{V,\tau}\mid V]\le2^s\), and Jensen proves (2). Private choices of addresses outside the counted tree would invalidate this argument.

For a fixed good \(V,\tau\), define kernel \(K\) on Alice's data giving all \(N\) simulated receivers in Section 4 over the \(t'(\tau)\) started rows (ignoring any unstarted rows, which are independent unused coordinates under \(P_{V,\tau}\)), prior to checking their extra bits. If the simulated distance test fails, output candidates and a failure symbol with no scores. Otherwise, in every started row each \(Y'\) differs from true \(Y\) on at most
\[
      D_* = D_0 + J + h
\]
unknown \(X\) addresses, by triangle inequality. This includes addresses with neither reveal. Construct the kernel by first generating all candidate \(Y'\)'s on the \(t'(\tau)\) started rows, then the scores, and adding independent or conditionally generated tapes. The output guess or the failure symbol is an efficient deterministic postprocessing given the transcript.

Relative to \(P_{V,\tau}\) this kernel has contraction at most
\[
  \theta=25N\rho^2+600NB/H,\qquad B=32(M+D_*),                   \tag{3}
\]
provided \(25N\rho^2\le1,\ H\ge16NB\). In the ignoring-\(U\) variant omit the first term and its condition. To prove this, take any alternative law \(Q\) on Alice. The candidate arrays cost at most \(25N\rho^2 D(Q\|P_{V,\tau})\) by the repeated binary bound and product rule across coordinates. Under the reference those arrays are independent of \(X\) since the leakage coins are independent of the slices. Conditional on the arrays, the row product rule and vector noisy shift lemma apply to \(X\), with dummy scores in the rejected case. The expected divergence of the alternative \(X\) conditional on the arrays from its reference is at most \(D(Q\|P_{V,\tau})\) by the chain rule and data processing on the joint law of \(X\) and arrays. This proves (3), including when the alternative correlates Alice's coins, \(U\) and \(X\) in arbitrary ways. The dependence on \(t\) enters only through logarithms in the thresholds.

**Predictor.** Given his real \(V,\tau\), Bob draws an independent \(A'\sim P_{V,\tau}\), performs the \(N\) trials on \(A'\) and the actual transcript, and uses the resulting output. On failure or invalid data output a default. He does not check consistency of Alice's extra messages with \(A'\). In particular he never needs rejection sampling at cost \(2^s\).

Here are details justifying comparison with Alice's test even for long outputs. For each fixed \(V,\tau\), partition the ordered support of the real \(F\) into at most \(4n+2\) consecutive classes. Isolate atoms of mass \(>1/n\), and greedily group each remaining run into maximal consecutive blocks of mass at most \(1/n\). Two consecutive blocks in a run have total mass \(>1/n\), giving the stated bound after adding the heavy atoms and at most one leftover per run. Use lexicographic order for strings and numerical order for numbers. Let \(G\) be the class. This partition is **only for analysis**. For a fixed guess its success interval is a union of whole classes plus parts of at most two light classes. For an independent guess conditional on \(V,\tau\), rounding the interval outward to classes therefore costs at most \(2/n\). The failure symbol has empty success interval.

Compare the joint law of \(G\) and trial data in Alice's test with the product of the true \(G\) law and \(P_{V,\tau}K\), conditional on \(V,\tau\). Its divergence on a good view is bounded by
\[
 \sum_j Q(G=j)D(Q_{A\mid G=j}K\|P_{V,\tau}K)
 \le\theta\left(D(Q_{V,\tau}\|P_{V,\tau})+\ln(4n+2)\right).
\]
Here \(Q\) abbreviates \(Q_{V,\tau}\). The identity before bounding the class entropy follows by expanding the conditioned likelihood ratio \(1_{G=j}/Q(G=j)\). Entropy is bounded by log cardinality by comparison with uniform. Use the outward-rounded success event, the TV inequality, (2), and Cauchy–Schwarz averaging **with the good indicator**, without conditioning on a rare good event. The probability of a successful trial on good views is at most
\[
 q+2/n+\sqrt{\theta(s\ln2+\ln(4n+2))/2}.
\]
Alice's acceptance also required no flag, which can only lower this probability. Consequently
\[
 p+q\ \ge\ 1-\alpha-4\eta-\frac{2^b}{N+1}-\frac2n
     -\sqrt{\theta(s\ln2+\ln(4n+2))/2}-\mathrm{negl}(n).          \tag{4}
\]
The statistical comparison does not require the distinguisher to compute an optimal likelihood ratio, or the predictor to know the partition.

## 6. Parameters, efficiency and limits

Take \(u\) strictly between \((a+\beta)/2\) and \(2g-a-\beta-a_0/2\), possible by the stated hypothesis. Then, suppressing only powers of \(\log n\),
\[
 N=\widetilde O(n^\beta),\quad B=\widetilde O(n^{1/2+a_0/2+u}),\quad
 \theta(s+\log n)=\widetilde O(n^{a+\beta-2u}+n^{a+\beta+a_0/2+u-2g})=o(1).
\]
Both prerequisites of (3) eventually hold. If honest Alice never uses \(U\), take a sufficiently small fixed dyadic \(\rho\), use \(s_0=0\) in the detector only, and the remaining exponent is \(a+\beta-2g\). This proves (1). In particular for fixed positive exponent improvement there is a polynomial margin, independent of how many polynomially many rows were called. The displayed finite bound can also be used for other regimes. It does not settle arbitrarily small logarithmic improvements.

* **Implementation.** Slices are sampled by drawing the remaining number of ones without replacement, with probabilities equal to the remaining fractions. All other posterior binary draws are ratios of polynomial-bit rationals for efficiently given dyadic \(p_0=a/2^k\) (integer \(0\le a\le 2^k\), precision \(k=\mathrm{poly}(n)\)), and reconstructing threshold-interval fair bits (Section 1) draws uniformly from \([0,a)\) or \([a,2^k)\) (size at most \(2^k\)). Use \(k+n^2\) fair coins per such draw with floor rounding, so even for a threshold interval of size at most \(2^k\) (including when \(k>n^2\)) the total variation rounding error is at most \(2^k\cdot 2^{-(k+n^2)}=2^{-n^2}\). The broad simulation uses the finite law in Section 2. Invalid slice requests return a default. Coupling fails only with negligible probability over all polynomially many draws, uniformly on valid histories. For the real executions couple the initial oracle arrays first and then execute the same deterministic algorithms with identical tapes. Rare invalid ideal data and adversarial behavior on them cost at most the initial coupling error. The attacks are worst-case PPT with bounded fair coins and replay the prescribed algorithms locally. They add no communication. Real and ideal tests differ negligibly even with rejection, since the trial count is capped.
* **Quantifiers.** For uniform compiler code and computable public parameter choices the attacks are uniform. Nonuniform polynomial-size compilers give polynomial-size attacks with the same compiler advice. This suffices against the corresponding nonuniform security claim. One cannot silently use a nonuniform attack against a uniform-only security definition. Taking the dimension equal to the security parameter already refutes a universal compiler for all growing polynomial dimensions. The \(o(1)\) in (1) need not be negligible. A constant gap from the security target suffices to contradict negligible security.
* **What this excludes.** Every branch-1 strategy in this model can inspect every estimate, correlate its reports, and adapt to the public history. The proof covers nonlinear coding across rows and limited syndromes. It needs no correctness in the erasure branch, no prescribed sender output, and no efficiency assumption about an optimal statistical adversary. A universal intermediate AWEC with the forbidden parameters cannot be saved by subsequent amplification.
* **What it leaves open.** The proof uses private-output channel access, independent uniform calls, a coordinate-based public tree, a specified delivery law and restricted extra communication. In particular, matching the asymmetric-output channel interface of Haitner, Mazor, Silbak, Tsfadia, and Yan (CRYPTO 2025), only Bob receives the noisy estimate \(z\); a public-output functionality that also gives \(z\) to Alice lies outside the barrier, since Alice could distinguish the narrow and broad oracles directly from \(z\) alone. Large reconciliation protocols, unrestricted branch-0 estimate-dependent feedback, arbitrary non-coordinate messages, chosen or correlated inputs across calls, code inspection, and rewinding the underlying protocol can escape it. A protocol generating its own branch correlated with its private data is not automatically an independent-choice compiler. OT combiners may use both branches with many deliberate corruptions. The result gives no impossibility for them outside the model. In particular the oracles have useful private randomized-response leakage, so no claim is made of a world with CDP but without OT. Neither an ordinary protocol separation nor a fully black-box separation against all constructions follows. A reduction from ordinary CDP protocols need not relativize to these channels. The unrestricted OT implication between Paper 2's threshold and the square-root scale remains the central question.

## 7. A second barrier allowing estimate-dependent feedback for bit OT

There is a way around the two-channel transfer issue for a binary target. It costs a smaller prediction advantage. **Drop the branch-0 restriction on the \(b\) extra Bob bits**. They may use all estimates. Keep the coordinate law, tree and other conventions. Let \(b\) be any fixed nonnegative integer, \(K=2^b+1\), and assume \(s=O(n^a)\) with \(a<g/K\), \(np_0+h=O(\sqrt n)\). Then no universal direct bit OT compiler exists in this class. Even the honest algorithms may use all local leakage and the extra bits may be interleaved arbitrarily. This claim uses an externally supplied choice or independent branch as in Section 1.

**Family of scales.** Set \(d=g/K\), \(\rho\asymp n^{-d/2}\) dyadic, and \(H_i=\lceil n^{1/2+2id}\rceil\), \(0\le i<K\). Channel \(i\) uses only the discrete Gaussian count noise of Section 2 with scale parameter \(H_i\). All meet the advertised bound for large \(n\), since \(H_{K-1}=o(L^2)\). Use the same pure-DP finite implementation. For \(i<j\) use the actual channel \(i\) and a single fictitious trial on \(j\). Indices are public constants of the attacks. They need no signaling in the actual protocol.

**Posterior estimate for the new narrow channel.** Fix the real initial view and revealed \(X\)'s as in Section 5. In one row, let \(m\) be the number of unknown active positions (all unknown positions for signs, those with \(Y=1\) for bits). Their count \(R\) of matches or ones has mass
\[
 p_r\ \propto\ \binom mr\exp(-\lambda_i(r-c)^2),\quad 0\le r\le m,
\]
where \(c\) is the observed count less the known contribution. This is efficiently sampled using rational weights. For ideal observations outside the finite support use a default in the implementation. Conditional on \(R\) the active bits are a uniform slice, the inactive unknown bits independent fair. If \(r_*\) is a mode then
\[
 \Pr(|R-r_*|\ge l)\le 2\exp(-\lambda_i l(l-1))\quad(l\ge1).
\]
Indeed successive rightward mass ratios decrease by at least the factor \(e^{-2\lambda_i}\) per step and start at most 1 from the mode. Compare each right-tail mass with the mass \(l\) positions to its left and sum. Reflect for the left tail. This covers endpoints and ties.

For a fixed candidate \(Y'\) differing in at most \(D_*\) unknown positions, the conditional mean \(f(r)=\mathbb E[W\mid R=r]\) is 1-Lipschitz. Each active bit has conditional mean \(r/m\) in match or one coordinates, with coefficient of absolute value at most 1 in \(W\). For \(m=0\) the count is constant. Conditional fluctuations have the slice bound of Section 3 with no artificial noise bits, using \(D_*+1\) in place of \(M+D_*\). Put \(S=H_i+D_*+1\). Splitting at half the deviation and using the mode tail for deviations at least 2 gives
\[
 \Pr(|W-f(r_*)|\ge x)\le 4e^{-x^2/(32S)} .
\]
For \(x<4\) the right side exceeds 1. Hence \(\mathbb E e^{(W-f(r_*))^2/(256S)}\le1+4/7<2\) by integration. Jensen and \((u-v)^2\le2u^2+2v^2\) give \(\mathbb E e^{(W-\mathbb EW)^2/(1024S)}\le2\) (use Cauchy–Schwarz for the half exponent). Thus (3) holds with \(N=1,\ B=1024S,\ H=H_j\). With the previous detector at \(s_0=s\), \(D_*=\widetilde O(n^{1/2+a/2+d/2})\). Uniformly over \(i<j\),
\[
 \theta(s+1)=\widetilde O\!\left(n^{a-d}+n^{a-2d}+n^{3a/2-3d/2}\right)=o(1).
\]
The conditional class comparison of Section 5 now uses just the actual bit, without interval rounding.

**Overlap in the delivery experiments.** Work with ideal laws. For each Alice view \(v=(A,\tau)\), define a common nonnegative weight \(w(v)\) equal to the initial Alice and public-coin probability times the coordinate likelihood, enforcing Alice's actions but ignoring all extra Bob constraints. This is common because the prior of \(Y\) given Alice and the crossover law do not involve the estimate. As in the forced-tree calculation, \(\sum_v w(v)\le 2^b\). Let \(r_i(v)\) be the probability that a single unfiltered fictitious trial at scale \(i\) matches the extra Bob bits. The actual delivery distribution on scale \(i\) is exactly \(w(v)r_i(v)\). In particular \(\sum_v w(v)r_i(v)=1\). By Cauchy–Schwarz and \(r_i^2\le r_i\),
\[
 \sum_{i<j}\sum_v w(v)r_i(v)r_j(v)
 \ \ge\ \tfrac12(K^2/2^b-K).
\]
Some ordered pair \(i<j\) therefore has overlap at least
\[
                 \omega=\frac{K/2^b-1}{K-1}>0 .                 \tag{5}
\]
The orientation is free because the overlap is symmetric.

**Signed prediction.** On actual scale \(i\), Alice scores a trial from \(j\) by \(+1\) for consistent and correct, \(-1\) for consistent and wrong, and 0 for inconsistent. Set the score to 0 on a detector flag or a candidate distance failure. Before these filters its expectation in delivery is at least the overlap minus \(2\alpha_j\). Indeed if \(e_j(v)\) is the conditional probability of a consistent wrong trial, then \(\sum_v w(v)r_i(v)e_j(v)\le\sum_v w(v)e_j(v)=\alpha_j\). The filters cost at most \(3\eta\). Alice tests with acceptance probability \((1+\mathrm{score})/2\), so erasure lowers the expected score by at most \(2p_{ij}\), where \(p_{ij}\) is the actual distinguishing advantage.

In erasure restrict to good views, losing at most \(\eta\) in the upper bound because bad unflagged views have that probability. On good views one must still handle a possible **negative score hidden by the flag**. Use the detector with a margin as follows. In delivery it flags with probability at most \(2\eta\). In erasure it flags with probability at most \(2\eta+p_i^{\rm flag}\), by the advantage of that separate efficient test. Thus removing the flag from the score on good views increases the upper bound cost by at most \(2\eta+p_i^{\rm flag}\). On good views the remaining signed expectation differs from independent-reference prediction by at most twice the TV bound of Section 5. Bob can check goodness from \(Y,\tau\), use the reference trial on good views and return a fair coin on bad views, candidate rejection, or inconsistency. His success \(q_{ij}\) satisfies
\[
 2q_{ij}-1 \ \ge\ \omega-2\alpha_j-2p_{ij}-p_i^{\rm flag}
                   -6\eta-2\sqrt{\theta(s+1)\ln2/2}-\mathrm{negl}(n)
\]
for a pair satisfying (5). The score when independently guessing on abstention has mean zero. The coupling to finite oracles is the same as before. With finitely many fixed pairs, if every channel had negligible correctness error and choice leakage and every predictor had negligible advantage over \(1/2\), this inequality would fail for large \(n\) (with the threshold depending on the fixed \(\varepsilon>0\), \(g,a,b\), and the compiler's big-\(O\) constants). Equivalently a fixed pair works infinitely often, so uniform security already fails for uniform compilers. This proof targets bit OT. A small positive advantage alone does not contradict a general AWEC with a large allowed prediction probability.

**Growing feedback, nonuniform version.** For example take \(s=O((\log n)^A)\) for fixed nonnegative integer \(A\), \(2^b\le(\log_2 n)^{1-\xi}\) with fixed \(0<\xi<1\). Use \(K=2^{b+1}\), \(H_0=\lceil n^{1/2+g}\rceil\), \(H_{i+1}=H_i\lceil\log_2 n\rceil^{A+8}\), \(\rho\asymp n^{-g/2}\). Then \(H_{K-1}=n^{1/2+g+o(1)}\), \(D_*=o(H_0)\), and \(\theta(s+1)=O((\log n)^{-8})\). The overlap in (5) is \(1/(K-1)\), much larger than the TV error. Choosing a maximizing pair at each length as advice refutes universality over nonuniform channel families against nonuniform attacks. No efficient uniform choice of a maximizing pair is assumed here.

## 8. Reproducible checks

Run [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-04/astra/verify.py) with Python 3. It uses standard-library exact finite enumerations and rational inequalities, plus labeled numerical checks of logs and Gaussian sums. It checks the source manuscript's Fejér constant separately. The proof above uses discrete concentration and contraction in place of that argument. Finite tests cannot establish the asymptotic security statement.

