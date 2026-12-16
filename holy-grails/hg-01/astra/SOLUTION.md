# A single logarithm for proper private thresholds, and a barrier for improper learning

Research note, 16 December 2026. All new arguments below are self-contained. These are proposed results, without a claim of priority or independent peer review.

## Verdict

Write $k=\log_2^* N$, stopping at 1. For fixed $0<\varepsilon\le1$, fixed $0<\alpha\le1/4$, $0<\beta\le1/4$, and $\delta(n)=c n^{-1-\gamma}$ with $0<c\le1/100$ and fixed $\gamma>0$, I obtain
\[
  \boxed{n_{\rm proper}=\Theta(k\log k)\quad (N\longrightarrow\infty).}
\]
The lower bound holds even if the hypothesis class is enlarged to any fixed finite VC dimension, and in fact much further. An unrestricted learner using $o(k\log k)$ samples must, even on a **single fixed input database**, put substantial mass outside every low-VC family. The database can be chosen independently of that family. The proof gives the quantitative meaning of both qualifications below. The same order of sample complexity holds for the interior point problem in this regime. Section 4 also gives the tight worst-case proper rate for finite VC-one classes of Littlestone dimension at most $L$, with $k$ replaced by $\log^* L$.

The upper bound changes how the recursive threshold algorithm uses the records at the two ends of the sample. A fixed number are used for scoring, and a separate random buffer is discarded. At the first affected scoring block we can match the remaining databases exactly by shifting just one buffer length. The lower bound erases **two adjacent support points together** and forces a large packing under one output law by Ramsey theory.

**Unresolved here** is the exact rate for unrestricted improper thresholds. Random bits indexed by the domain defeat a crucial packing step. I do not have a superlinear lower bound in that model. The general worst-case Littlestone question in the brief has already been answered by others.

## Literature audit

I checked the arXiv records and relevant theorem statements, including the December revision, as of the date above.

* [Alon, Livni, Malliaris and Moran](https://arxiv.org/abs/1806.00949) proved necessity and the improper threshold lower bound. [Bun, Livni and Moran](https://arxiv.org/abs/2003.00563) proved sufficiency. [Ghazi, Golowich, Kumar and Manurangsi](https://arxiv.org/abs/2012.03893) gave a polynomial **proper** bound. The supplied IDs [2004.01850](https://arxiv.org/abs/2004.01850) and [2011.09700](https://arxiv.org/abs/2011.09700) concern other subjects.
* [Moran and Yan](https://arxiv.org/abs/2610.23160) give a nearly linear $O(L\log L)$ general dependence in the usual constant-utility, constant-$\varepsilon$, inverse-polynomial-slack regime. [Stemmer and Tsfadia, v2, December 13, Theorem 1.1](https://arxiv.org/pdf/2611.39890v2) give finite classes with VC at most two and Littlestone dimension at most $L$ requiring $\Omega(L\log L)$ samples even for improper learners with $\alpha=\beta=1/10$, $\varepsilon=1$, $\delta=1/(2n^{1.1})$. Their footnote gives $\Omega(L)$ for $1/(2n)$. This is a worst-case result. It does not impose that cost on every class.
* [Kaplan, Ligett, Mansour, Naor and Stemmer](https://arxiv.org/abs/1911.10137) gave the older exponent $1.5$. [Cohen, Lyu, Nelson, Sarlós and Stemmer, §3, Theorem 3.9](https://arxiv.org/pdf/2211.06387) already gave a proper $O(k\log^2(k/(\beta\delta))/(\alpha\varepsilon))$ bound. The heavy path, border and recursive depth ideas below come from that line of work. My comparison is with their displayed bound, not a claim that no other manuscript has improved it.
* [Dharangutte and Sanyal, Theorem 4 and Corollary 1](https://arxiv.org/pdf/2610.41980) extend the $\Omega(k)$ improper lower bound to slack of order a sufficiently small constant divided by sample size. My proof uses the classical homogeneous-subset approach in a different way. The group calculation also draws on the erasure idea in Stemmer and Tsfadia. The elementary proper lower bound alone can also be motivated by replicating records in the [Bun, Nissim, Stemmer and Vadhan interior point lower bound](https://arxiv.org/abs/1504.07553). The output-law obstruction is the stronger assertion here.

## 1. Definitions and quantitative upper bound

Inputs are multisets, with multiplicities counted. Add/remove neighbors differ by one insertion. Replacement neighbors have equal size and differ by one substitution. DP means $P_D(E)\le e^\varepsilon P_{D'}(E)+\delta$ for every ordered neighboring pair and event. Littlestone dimension is the largest depth of a complete binary tree with instances at internal nodes and outgoing edge labels 0 and 1, each root-to-leaf path realized by one concept on its queried instances. A sample split uses a uniform random ordering independent of the values (couple the same row permutation on neighbors). All private learning statements use replacement privacy on arbitrary labeled samples, including unrealizable ones. The interior point (IP) task on a nonempty multiset returns a value between its minimum and maximum, inclusive. The threshold class on $[N]$ uses $h_a(x)=1[x\le a]$ for $0\le a\le N$. PAC success means population error at most $\alpha$ with probability at least $1-\beta$ on every realizable i.i.d. sample distribution.

For $0<\varepsilon\le1$, $0<\delta,\beta<1$, $0<\alpha<1$, the proper learner below uses
\[
 O\left(\frac{1+\log^* N}{\alpha\varepsilon}
     \log\frac{10^6(1+\log^* N)}{\beta\min(\delta,\varepsilon)}\right).
\]
In particular there is only one logarithmic factor multiplying the iterated logarithm. A second elementary bound $O((1+\log(1/\beta))/(\alpha\delta))$ applies when slack is large, as explained at the end. Natural logs are used except for tree heights, powers-of-two towers and $\log^*$.

### 1.1 Interior point algorithm

Use public ordered universe size $M\ge1$. Let $D$ be the number of iterations of $M\mapsto 1+\lceil\log_2 M\rceil$ before size at most 8. This shrinks strictly above 8. With $T_0=1$, $T_{j+1}=2^{T_j}$, a size at most $2T_j$ maps to at most $2+T_{j-1}\le2T_{j-1}$ for $j\ge2$. Hence $D\le1+\log^*M$. Set
\[
 b=\varepsilon/40,\qquad B=\frac{10^6(D+1)}{\beta\min(\delta,\varepsilon)},
 \qquad t=\lceil64\ln(B)/b\rceil,\qquad n_0=(8D+2)t.
\]
We prove IP utility and privacy on all sizes $n_0,\ldots,n_0+4$. A size outside this band is never needed for the learner. For the IP primitive the privacy claim is restricted to neighboring pairs in the band.

For a multiset $F$ let $s_F(z)=\min(\#\{x\in F:x\le z\},\#\{x\in F:x\ge z\})$. A draw with score $s$ on a finite list gives each index probability proportional to $\exp(bs)$. Use independent draws except for the explicitly shared threshold noise. Draw one real $R$ with density $(b/2)e^{-b|r|}$ for the whole run. At each nonbase level use one fresh noise $Z$ of the same law. Each buffer $J$ is independent with
\[
 \Pr[J=j]\ \propto\ e^{-b|j-t|},\qquad 0\le j\le 2t,\quad j\text{ integral}.
\]
All levels use the original $t,b$.

1. For size of universe at most 8, draw from the universe with score $s_F$ on the current database $F$ and return.
2. Save the first $t$ records in increasing order as a scoring block, then discard these and the following $J$ records. Repeat on the remaining data in decreasing order with a fresh buffer. Write $C$ for the multiset union of the two saved blocks and $A$ for the remainder. Buffers never enter $C$.
3. Put the universe in order on the leaves of a complete tree of height $H=\lceil\log_2 M_{\rm current}\rceil$, appending empty leaves on the right. Weights count records of $A$ below each node. For each internal node $v$ let $q(v)$ be the smaller child weight. Set $G=\max_v q(v)$ over **all** internal nodes.
4. If $G+Z\ge3t/4+R$, draw among nodes with $q(v)>0$ with score $q(v)$ and return the rightmost leaf of the selected left child. If no such node exists, return the first real leaf. This last case will only matter on bad noise.
5. Otherwise follow the heavier child from the root to a leaf, breaking ties to the left. Give a record depth $j$ if it goes off the path at the node of depth $j$, using root depth zero. Give records at the final leaf depth $H$. Delete the largest $2t$ depth values, counting multiplicities. Recurse on the remaining depth multiset over $\{0,\ldots,H\}$.
6. For the returned depth $d$, take the path node $v$ at depth $d$. Form the list of its leftmost and rightmost leaves and, if internal, the rightmost leaf of its left child. Clamp each index into the real universe and retain repetitions. Draw one index with score $s_C$ and return its value.

At most $8t$ records are lost per recursion. Thus the base has at least $2t$ records, and before deletion in step 5 there are at least $4t$. No decision consults the original sample size beyond ensuring sufficient input.

### 1.2 Utility

At base, a median scores at least $t$. At a heavy stop with $G>0$ the two children straddle the returned cut. At a continuing level, suppose the recursive result is interior. The node at depth $d$ contains at least $2t+1$ records since the deleted depths and at least one retained depth are at least $d$. If any record is outside this node, at least one endpoint is interior to $A$. If all are inside, the least retained depth is at least $d$, hence is $d$. For an internal node some record then leaves at $d$ and the heavier child is also nonempty. The split is interior. For a leaf the value itself works. Clamping preserves an interior candidate. Every value interior to $A$ scores at least $t$ on $C$, and positive score on $C$ implies interiority to the pre-trim data.

For the proof below call a trajectory good if

* all $D+1$ real noises, including unused ones, have modulus at most $t/16$, and no buffer takes either endpoint,
* a heavy choice, if made, has $q\ge2$,
* the base and each returning list draw, when used, have positive score.

The noise condition implies $G\ge5t/8$ at a stop and $G<7t/8$ on continuation. At most $|A|-1$ nodes have positive score, by contracting one-child paths in the subtree of occupied leaves (a nonempty full binary tree has one fewer internal nodes than leaves by counting edges). Thus the probability of choosing a score-one node at a stop with good noises is at most $(n_0+4)e^{b(1-5t/8)}$. The probability of a zero score at base is at most $8e^{-bt}$, and at most $3e^{-bt}$ at each return given success below. Counting the first failure in the order of computation yields
\[
 p_{\rm bad}\le (D+1)e^{-bt/16}+4D e^{-bt}
      +(n_0+4)e^{b(1-5t/8)}+(8+3D)e^{-bt}<B^{-2}.
\]
Here the buffer normalizer is at least one, $1/b\le B$, $t\le65B^2$, $n_0+4\le 700 B^3$, $D+1\le B$, $B\ge10^6$ and $bt\ge64\ln B$. Every good run succeeds. This proof uses a union bound, without assuming privacy conditional on utility.

### 1.3 Privacy by an injective change of variables

Compare a good trajectory on the source with a trajectory on an add/remove neighbor (the target). Both directions are required. The following two elementary facts are useful.

**Fixed scoring block with discarded buffer.** If the sorted larger list has its extra record after rank $t$, use the same buffer. The scoring blocks agree and the remainders still differ by one insertion. Indeed if the extra record was discarded, the larger remainder instead has one displaced boundary record. If its rank is at most $t$, use a buffer one larger on the larger database than on the smaller. The remaining lists now agree exactly, and the scoring blocks differ by at most one substitution. For ties place the extra record after identical records, so the shift is needed exactly when the two length-$t$ blocks differ. On a good source trajectory either shift is allowed and the density ratio is at most $e^b$. Once this happens all later buffers can be identical. This works with either ordering and permits scoring after recursion. It is essential that buffer contents are ignored.

**Depth stability.** Suppose $G<t$ on both adjacent remainders. Until the first path divergence all depth counts above that node agree up to the extra record. At a divergence the smaller database has child weights differing by at most one, with a tie or near tie. In fact both children there have weight at most $t$ in the larger database, since changing a winner by one insertion requires a tie on one side and the smaller child in both trees is at most $t-1$. Thus the entire divergent subtree has size at most $2t$ on both sides. All its depths are among the deleted values. Formally, replace all depths in that subtree on both sides by the divergence depth. This leaves both retained multisets unchanged, and the modified depth lists differ by one insertion. Removing the same number of largest values preserves that relation. The same conclusion holds when there is no divergence. Moreover any depth interior to the source retained list is on the common path, since its node has source weight at least $2t+1$. The argument includes duplicates and a last-level tie.

Pre-draw all buffer and real noises. Map the source trajectory as follows.

* Apply the buffer rule in chronological order until synchronization, then copy all later buffers, including unused ones. Use $R'=R+1$. Copy each $Z$ except at the unique heavy stop, if any, where $Z'=Z+2$.
* Indeed at each visited comparison the two $G$ values differ by at most one, since every smaller-child count and hence the maximum has that sensitivity. The shifts preserve every negative decision and the possible positive one. On continuation the target has $G<7t/8+1<t$, so depth stability proves the induction to the next level. Synchronized data stay equal. The total real-noise density ratio is at most $e^{3b}$.
* Copy every sampled index. A heavy node of score at least two remains available. Here a heavy index is its absolute tree address, independent of which other nodes are eligible. Base lists agree. At every return the copied recursive answer is the same and interior on the source, so depth stability makes the candidate lists identical, even if the target is outside the good set. This establishes that all copied choices are defined.

For a common list with scores differing pointwise by at most one, the probability ratio for an index is at most $e^{2b}$ by comparing numerator and normalization. This applies at base and to at most one affected return, because only one scoring block can change. At the heavy stop each target-only node has score one. If $W,W'$ are the source and target normalizers then
\[
 W'\le e^b W+(n_0+4)e^b,\qquad
 (n_0+4)e^b/W\le (n_0+4)e^{b(1-5t/8)}<B^{-2}\le b.
\]
Consequently $W'/W\le e^{2b}$ since $e^{2b}-e^b\ge b$, and the heavy probability ratio is at most $e^{3b}$. Base and heavy stops are mutually exclusive.

There is no multiplicity factor in this comparison. For a fixed ordered pair of inputs, a target trajectory determines the stopping level and hence the inverse real-noise shifts. Reconstruct both descents from the top. Before each buffer one knows the two lists and thus knows whether that buffer was shifted and in which direction. This determines all source buffers by induction. Unused buffers are copied. The discrete choices were copied by index. The map is therefore injective, piecewise a translation of the continuous coordinates with unit Jacobian. Integrating on the good source trajectories with output in any event and adding their complement gives
\[
 P(E)\le e^{(3+1+3+2)b}P'(E)+B^{-2}.
\]
This holds in either direction. No transcript containing the block lengths is released. The stored trajectory is only an integration variable.

### 1.4 PAC conversion

Run the primitive over $0,\ldots,N$, so $M=N+1$. Let $r=n_0/2$. Build an IP input of the $r$ largest positive $x$ values (pad with zeros) and the $r$ smallest negative $x-1$ values (pad with $N$). Equivalently include $r$ dummy records of each appropriate kind before selecting. A substitution changes at most one selected value per side, even on inconsistent data. Connect the two multisets by at most four add/remove steps, inserting before deleting so the sizes stay in the asserted band. Iterating the DP inequality gives loss at most $36b\le\varepsilon$ and slack at most $4e^{36b}B^{-2}<\delta$. Return the threshold indexed by the IP answer.

Take
\[
 n=\left\lceil(8r+16\ln(4/\beta))/\alpha\right\rceil .
\]
On each side of the true cut with mass greater than $\alpha$, take the shortest segment adjacent to the cut of mass greater than $\alpha$. Except with probability $\beta/2$ each such segment contains at least $r$ samples. Indeed for its count $X$ of mean $\mu>n\alpha$, $\Pr[X\le\mu/2]\le e^{\mu/2}\mathbb E e^{-X}\le e^{-(1/2-e^{-1})\mu}\le e^{-\mu/8}$ by independence. Any cut making error greater than $\alpha$ misses an entire such segment on one side, placing it strictly outside the IP range. Here negative points are shifted down by one precisely to handle discrete endpoints. Thus the total failure is at most $\beta/2+B^{-2}<\beta$. This proves the claimed upper bound.


Two useful edge regimes are elementary. For $\delta>0$ learn nonprivately from a uniform subset of $s=\lceil \ln(1/\beta)/\alpha\rceil$ rows, using the largest positive or zero. The one-sided segment argument gives failure at most $(1-\alpha)^s$. At $n=\lceil s/\delta\rceil$ a given row is used with probability at most $\delta$, so coupling the indices gives $(0,\delta)$-DP. For pure privacy $\varepsilon>0$, draw among the $N+1$ cuts with weight $\exp(-\varepsilon\,\#\text{errors}/2)$. The common-list calculation proves privacy. Each cut of population error greater than $\alpha$ has expected weight at most $\exp(-n\alpha(1-e^{-\varepsilon/2}))$, while the true cut contributes one. Thus $n\ge\ln((N+1)/\beta)/(\alpha(1-e^{-\varepsilon/2}))$ suffices. These alternatives explain why a $k\log k$ assertion cannot be uniform in all slack regimes.

## 2. A lower bound on the complexity of the output law

All probabilities below include the learner's internal randomness. Outputs are Boolean functions, represented however the learner likes. For a law $Q$ on such functions, write
\[
 d_Q(x,y)=Q\{h:h(x)\ne h(y)\}.
\]
This is a pseudometric. A set is $\eta$-separated when all its distinct pairs have distance at least $\eta$.

### 2.1 Explicit Ramsey bound

For $c_0\ge2$ colors and $s\ge j\ge1$ put
\[
 R_1(s;c_0)=c_0s+1,\qquad
 R_j(s;c_0)=(r+1)c_0^{r^j},\quad r=R_{j-1}(s;c_0).
\]
Every coloring of the $j$-subsets of an ordered set of at least $R_j$ points has a monochromatic $s$-set. For $j=1$ use pigeonholing. Otherwise select $r$ points in order, always taking the least point of a remaining pool. Each time a new $(j-1)$-subset of the selected points is completed, restrict the pool to a largest color class for its one-point extensions. At most $r^j$ refinements divide pool size by at most $c_0$ each, and at most $r$ extractions subtract one each. The pool therefore always has at least one final witness. The induced color of each $(j-1)$-subset applies to every later selected extension. Apply induction and take the first $j-1$ elements of each $j$-subset of the resulting homogeneous set to verify the claim.

### 2.2 Two-point erasure theorem

Fix even $m\ge2$, integer $K\ge2$, $n\ge1$, $0<\alpha,\beta\le1/4$. Assume an $(\varepsilon,\delta)$-private realizable PAC learner for thresholds on $[N]$ with these parameters, $\varepsilon\ge0$. Define
\[
 p=8\alpha/m,\quad U=(1+p(e^\varepsilon-1))^n,\qquad
 V=\begin{cases}\delta (U-1)/(e^\varepsilon-1)&\varepsilon>0,\\
                 \delta np&\varepsilon=0.\end{cases}
\]
If
\[
 N-1\ge R_m(K+m;(m+1)^{n+1}),\qquad (m-1)V\le1/4,
\]
there is a **single realizable database** $S$ of size $n$ such that under the output law $Q$ on $S$, some $K$ points are $\eta$-separated for $\eta=1/(2mU)$.

**Proof.** For each ordered $m$-subset $x_1<\cdots<x_m$ of $\{2,\ldots,N\}$ put mass $4\alpha/m$ on each point and the rest on $1$. Give 1 and the first half positive labels, the second half negative labels. A function constant on the $m$ points makes error at least $2\alpha$. Thus the sum over adjacent pairs of output disagreement probabilities on the random sample is at least $1-\beta$. Pick an index $i$ attaining at least $(1-\beta)/(m-1)$.

Represent the i.i.d. sample by its index word $w\in\{0,\ldots,m\}^n$, with zero standing for the positive dummy 1. Erase every occurrence of $i,i+1$ to zero. If $a$ occurrences were erased, a fixed-word event probability on the original sample is bounded by
\[
 e^{a\varepsilon} Q_w(E)+\delta\sum_{j=0}^{a-1}e^{j\varepsilon},
\]
where $Q_w$ is the output law on the erased sample. This follows by iterating the neighbor inequality, including an empty sum for $a=0$. The event is disagreement at $x_i,x_{i+1}$. Since $a$ is binomial with parameters $n,p$, the expected multiplier is $U$ and the expected additive term is $V$. Hence some word in the support satisfies
\[
 Q_w(E)\ge ((1-\beta)/(m-1)-V)/U\ge1/(2mU).
\]
Choose witnesses deterministically, and color by $(i,w)$, using at most $(m+1)^{n+1}$ colors.

Find a monochromatic $(K+m)$-set. Fix the smallest $i-1$ and the largest $m-i-1$ elements as the other coordinates. Any two of the middle $K$ points can fill the erased positions in increasing order. The erased word now specifies precisely the same labeled database for every pair. In particular its labels are consistent with a threshold, even if a side is absent. This proves the assertion. $\square$

The result is stronger than merely requiring a large union of possible outputs over all inputs. For example, tossing a rare coin and switching to a huge output class does not suffice if the total exceptional mass is below $\eta/2$ on this database.

### 2.3 Conversion to VC dimension

A family has VC dimension $v$ when $v$ is the largest size of a set on which all binary patterns occur. If $Q(\mathcal F)\ge1-\eta/2$ for a family of VC dimension $v$, the theorem forces
\[
 K\le (s+1)^{2^{v+1}},\qquad s=\lceil 6\ln K/\eta\rceil .
\]
Indeed conditioning $Q$ on the family leaves each distance at least $\eta/2$. Draw $s$ independent functions from this conditional law. The probability of any colliding pair of prediction columns is at most $\binom K2 e^{-s\eta/2}<1$. Thus there exist $s$ functions with $K$ different columns.

The column family on the $s$ row indices has VC dimension less than $2^{v+1}$. Otherwise take $2^{v+1}$ shattered rows indexed by all $(v+1)$-bit vectors. For each bit there exists a column on those rows equal to that bit, so the resulting $v+1$ points are shattered by the rows. For completeness a family on $s$ coordinates with VC dimension at most $d$ has at most $\sum_{j=0}^d\binom{s}{j}$ patterns. Project away the final coordinate and count distinct prefixes once, then add those occurring with both last bits. The former have dimension at most $d$, the latter at most $d-1$ since the final bit extends any shattering. Induct using Pascal's identity, starting with at most one pattern for zero coordinates or dimension zero and zero patterns for the empty family. The sum is at most $(s+1)^d$ for $d\ge1$ by encoding each subset as a padded sorted list. This proves the bound.

### 2.4 Interior points directly

For an IP algorithm on $[N]$ private under replacement and successful with probability at least $3/4$ on every size-$n$ multiset, the same hypotheses with $p=2/m$ and $N\ge R_m(K+m;(m+1)^{n+1})$ imply $\lfloor K/2\rfloor\le 2mU$. Indeed sample uniformly from an $m$-set, use the events that the returned point belongs to $[x_i,x_{i+1}]$, and erase both indices to the public value 1. These events cover every success. The identical argument gives probability at least $\eta$ under one law for every middle pair. Take $\lfloor K/2\rfloor$ disjoint consecutive pairs, whose closed intervals are disjoint. This also applies if IP privacy is add/remove on all sizes, with the replacement parameters obtained from two steps, namely $2\varepsilon,(1+e^\varepsilon)\delta$.

### 2.5 Rates and constants

Take $k=\log^* N$, $m=2\lfloor k/16\rfloor$, $K=T_{\lfloor k/2\rfloor}$ for sufficiently large $k$. Fix the parameters in the verdict. For the lower bound assume $n\le a m\ln m$ where
\[
 0<a\le\frac{\gamma}{32\alpha(e^\varepsilon-1)} .
\]
Then $U\le\exp(8\alpha(e^\varepsilon-1)n/m)\le m^{\gamma/4}$, and
\[
 (m-1)V\le 8\alpha\,\delta n\, U.
\]
The latter follows by factoring $(1+u)^n-1\le nu(1+u)^n$ for $u\ge0$. For $n\le\sqrt m$, $U\le2$ eventually and the bound is at most $16\alpha c\le0.04$. For $n>\sqrt m$ it is at most $8\alpha c m^{-\gamma/4}$. This avoids assuming a preliminary linear lower bound and includes $n=1$. The argument works unchanged for smaller slack. In the IP version replace $8\alpha$ by 2 and take $a\le\gamma/(8(e^\varepsilon-1))$.

Here are explicit tower comparisons. Put $c_0=(m+1)^{n+1}$. Eventually $c_0\le K/4$ because $\ln c_0=O(k(\ln k)^2)$ while $\ln K=(\ln 2)T_{\lfloor k/2\rfloor-1}$ grows faster than any polynomial in $k$ (already $T_j\ge2^j$). Thus $R_1\le K^2\le2^K$. At each subsequent step $r\ge 2^{16}$, $j\le m\le\sqrt r$, and $c_0\le r$. Hence
\[
 \log_2 R_j\le 2 r^{j+1}\le 2^r.
\]
For the last inequality use $\log_2 r\le\sqrt r/2$ for $r\ge2^{16}$, which follows by differentiation, and $1+(\sqrt r+1)\sqrt r/2\le r$. It follows that $\log^* R_m\le\lfloor k/2\rfloor+1+2(m-1)\le k-2$ eventually. Thus $R_m<N-1$ since $N>T_{k-1}$. These comparisons use actual tower heights, with no asymptotic inversion of a hidden Ramsey constant.

For the VC bound, $s\le 1+12m^{1+\gamma/4}\ln K$. Therefore $\log_2(s+1)\le 2\log_2\log_2 K$ eventually. The necessary inequality implies
\[
 v\ge \log_2\log_2 K-\log_2(2\log_2\log_2 K)-1
      > T_{\lfloor k/3\rfloor}
\]
eventually, since $\log_2\log_2 K=T_{\lfloor k/2\rfloor-2}$. Consequently on the witness input **every** family of VC dimension at most $T_{\lfloor k/3\rfloor}$ misses probability greater than $1/(4mU)\ge 1/(4m^{1+\gamma/4})$. This is an obstruction even for growing VC dimension. In particular proper thresholds have VC dimension one for $N\ge1$, as the two-point pattern $(0,1)$ is impossible. The IP disjoint-pair inequality also fails for this $K$. This proves both lower bounds.

For the matching upper bounds the sample-size-dependent slack must be respected. Design the algorithm at $\delta'=ck^{-2(1+\gamma)}$ for $k\ge2$. Its fixed-parameter sample count is $O(k\ln k)$, hence at most $k^2$ eventually. Thus $\delta'\le c n^{-1-\gamma}$ at the actual count. For IP under replacement use two add/remove steps inside the band. If an all-sizes add/remove algorithm with utility at one public size is desired, take the smallest $n_0$ of the input augmented by $n_0$ public maxima. This agrees with the input at size $n_0$, and two in-band steps give privacy on all sizes.

## 3. Limits, negative controls and edge cases

* The unrestricted-improper gap in the specified regime is still $\Omega(k)$ versus $O(k\ln k)$ in this note. With independent fair labels on the domain, $d_Q(x,y)=1/2$ for all distinct points. This law is even data independent. It is not a learner, but demonstrates precisely why large packing alone gives no contradiction. More pointedly, on a domain of repeated support points, independent randomized responses based on each point's signed label count have excellent accuracy on those points once counts are high. For instance sample each bit with log odds $(\varepsilon/2)(\#1-\#0)$ at its point. Each insertion changes the log probability of either output bit by at most $\varepsilon/2$ by differentiation, hence the whole vector is pure replacement $\varepsilon$-DP. At a consistent point with $u$ copies the error is $1/(1+e^{\varepsilon u/2})$. This defeats an attempted extension using only repeated-support distributions. It does not learn under arbitrary distributions.
* Scoring the buffer as well as the fixed prefix would invalidate the one-shift argument. An insertion after the fixed prefix but inside the buffer could then change the score before synchronization. Deterministic buffer length would eliminate the matching shifted atom. The bounds above concern this modified algorithm, not a stronger privacy analysis of every reorder-and-slice protocol.
* The finite inequalities allow arbitrarily small positive $\varepsilon$ and slack. The asymptotic equivalence fixes $\varepsilon$ and does not claim optimal constants, arbitrary joint parameter dependence, or a tight interpolation as $\gamma\downarrow0$. At $\varepsilon=0$ use the stated binomial limit and subsampling for positive slack. When both privacy parameters vanish, all fixed-size databases have the same output law by connectedness, which cannot learn even the two constant labels on one point for $\alpha,\beta<1/2$. For $\varepsilon>1$ the upper algorithm can use 1. A fixed positive $\delta$ allows the domain-independent subsampling bound.
* The upper algorithm includes singleton universes, repeated values, empty label sides, padding, a terminal heavy leaf and sizes not powers of two. For IP on one point no data are necessary to name the only possible value under a nonempty-input promise. For thresholds the two constants are retained. The asymptotic choice of $m$ is used only when large enough, and otherwise only the explicit finite implications apply. The corrected general-class comparison is asymptotic too. A nonempty class of Littlestone dimension zero has just one distinct function, since disagreement would shatter a depth-one tree. For thresholds the exact Littlestone dimension is $\lfloor\log_2(N+1)\rfloor$ since distinct leaves need distinct cuts and one can recursively split any consecutive set of at least $2^h$ cut indices into two parts of size at least $2^{h-1}$ by a point query. No general lower bound here is asserted for each class of a given dimension.
* All sample counts are information-theoretic. Exact real-valued sampling is part of the mathematical model. The companion Python suite checks finite identities and enumerates small cases. It cannot certify novelty, asymptotics or the continuous privacy statement by experiment.


## 4. Extension to proper learning of VC-one classes

Here is a further consequence, using the tree viewpoint of [Chao Yan, Theorems 1 and 2](https://arxiv.org/pdf/2505.06581). The finite list construction in the last step avoids repeated private searches. In particular at the fixed parameters of the verdict the **worst-case proper** cost over nonempty finite classes of VC dimension at most one and Littlestone dimension at most $L$ is
\[
 \Theta\big((\log^* L)\ln(\log^* L)\big)\qquad(L\to\infty).
\]
For the lower bound take the threshold class with $N=2^L-1$. Here is an explicit upper bound. Assume finite domains and classes and $0<\alpha,\beta,\delta<1$, $0<\varepsilon\le1$. For $L=0$ return the sole concept.

**Tree.** XOR the labels and concepts with a public member $h_0$, so the zero function is present. This preserves shattering on sets and on mistake trees (swap outgoing labels at each node where $h_0$ is one). For each point $x$ consider the set $V_x$ of concepts positive there. Discard empty sets and merge equal sets. Any two intersecting sets are nested, since otherwise the intersection, both differences and the zero function shatter the two points. Add a root containing all concepts. Each nonroot node has a unique smallest strict superset as parent. A concept occupies a chain starting at the root and ending where it belongs to no child, called its terminal node. At most one concept terminates at a given node, since all its labels are determined by that chain. A path of length $h$ edges gives $h+1$ distinct row patterns on the queried nodes, by taking a witness from each successive difference and one from the last set. These are all prefix patterns and admit a mistake tree of depth $\lfloor\log_2(h+1)\rfloor$ by binary search. Thus every depth is below $2^{L+1}$. On realizable data every positive example corresponds to a node containing the target.

**Finding a prefix.** Use the IP parameters of §1.1 at $M=2^{L+1}$, with the original $\varepsilon,\delta,\beta$, and put $r=n_0$. Use a first sample of
\[
 n_1=\lceil (32r+64\ln(8/\beta))/\alpha\rceil
\]
rows. Map positive examples at nonempty nodes to their depths, everything else to 0. Take ranks $r+1,\ldots,2r$ in decreasing order. A substitution changes this window by at most one substitution. To see it, first delete the differing row and compare the two possible insertions into the common sorted list. If the window starts at $a$ and ends at $b'$, the common ranks $a,\ldots,b'-1$ lie in both windows. Run IP on the window to get a depth $d$. Two in-band steps give $(18b,4B^{-2})$-DP.

For $d=0$ use the root. Otherwise count the depth-$d$ ancestors of all positive nonempty nodes at depth at least $d$ on the first sample. For each distinct observed ancestor add independent real noise of density $(b/2)e^{-b|z|}$ to its count, and keep only noisy counts above $1+\ln B/b$. Use the largest survivor, or the root if none. For fixed $d$ this is $(2b,2/B)$-DP. Indeed on common keys the total absolute count change is at most two, and each side has at most one exclusive key of count one surviving with probability $1/(2B)$. Removing exclusive outputs from each experiment changes any event probability by at most $1/(2B)$, giving slack $(1+e^{2b})/(2B)<2/B$. Adaptive composition here follows by integrating the second inequality over the first law, then applying the first inequality to a function in $[0,1]$ via its level sets. The combined loss is at most $20b$ with slack $2/B+4e^{2b}B^{-2}<\delta$.

Except with probability $\beta/8$, the returned IP is interior and the ancestor selection is correct on realizable data. In fact IP failure costs at most $B^{-2}$, and at any positive interior depth there are at least $r$ votes, all identical. Their noisy count falls below threshold with probability at most $1/B$ since $r\ge2t$. If there exists a depth $j\ge1$ where the probability of a positive example of depth at least $j$ exceeds $\alpha/8$, take the largest such $j$. Except with probability $\beta/8$, at least $2r$ examples have this property by the binomial bound in §1.4. Thus $d\ge j$ in that case. In all cases the selected node contains the target and the mass of positives strictly deeper than it is at most $\alpha/8$, outside total failure probability $\beta/4$. The prefix predictor is one exactly at nodes on the selected root path, excluding the root. It has no false positives, but need not itself belong to the class.

**A finite list of proper extensions.** Put $J=\lceil8/\alpha\rceil$. Start at the selected node with budget $J$. At a node with a terminating concept, list it and stop that branch. With zero budget list any concept in the node. Otherwise, with budget $u>0$ and no terminating concept, there must be $f\ge2$ children, since these disjoint proper subsets cover the node. If $f>u+1$, list one arbitrary representative from each of $u+1$ distinct children. If $f\le u+1$, recurse on all children with budget $u-(f-1)$. The list has at most $2^J$ entries by induction using $u+1\le 2^u$ and $f\le2^{f-1}$.

Follow the target through this construction. If it encounters a listed terminating concept at an ancestor, that concept has no extra false positives. Otherwise each skipped sibling supplies at least one listed concept. Count $f-1$ siblings at each full recursive step and at least $u$ nontarget choices if stopped by a large fanout. Unless stopped by a terminating concept, at least $J$ pairwise incomparable nontarget nodes are thereby available, including when the budget reaches zero. The sets of domain points whose nonempty nodes lie in those respective subtrees are disjoint. One has mass at most $1/J$. Its listed representative can add false positives only there because all earlier ancestors contain the target. Every listed concept retains the selected prefix. Thus some listed concept has total error at most $\alpha/4$ on the good first-sample event.

**Validation.** Use an independent second sample of
\[
 n_2=\left\lceil 4(J\ln 2+\ln(2/\beta))/(b\alpha)\right\rceil
\]
and draw an entry with weight $\exp(-b\,\#\text{errors})$. Undo the XOR. Conditional on the list this costs $2b$ under replacement. A change to the first block affects the answer only through private postprocessing, and a change to the second affects only validation. For a bad entry of risk greater than $\alpha$ compare its weight with that of a fixed good entry of risk at most $\alpha/4$. For one example let $Y$ be good loss minus bad loss. Then $\mathbb E e^{bY}\le 1+(e^b-1)\alpha/4-(1-e^{-b})\alpha\le 1-b\alpha/4$, since on $0<b\le1/40$ one has $e^b-1\le 2b$ and $1-e^{-b}\ge3b/4$ by integration. This inequality includes simultaneous errors, whose two correction terms sum to a nonnegative amount. Independence and a union bound give failure at most $2^J e^{-n_2 b\alpha/4}\le\beta/2$. This proves the claimed upper bound with $n_1+n_2$ samples. At fixed utility, the validation cost is independent of $L$, and the same slack substitution as in §2.5 applies with $k$ replaced by $\log^* L$. No optimality in $\alpha$ is claimed.


## 5. Verification scope

Run `python3 -B verify.py` in this directory. The checks include all low-score insertion pairs in several small tree grids, both directions of the buffer map, coupled descents, full one-round output probabilities by summing discrete choices and integrating the Laplace comparison, and small-class enumeration. The one-round calculation uses $\Pr[Z-R\ge u]=(2+bu)e^{-bu}/4$ for $u\ge0$, obtained by splitting the integral over $R$ at $-u$ and zero and using symmetry for negative $u$. Its additional finite bound charges actual endpoint, unstable, low-score and normalization events. A single insertion adds at most one branching node because it adds at most one occupied leaf and existing branches remain. Thus the normalizer check there uses $W'\le e^b(W+1)$. These toy tests deliberately use smaller sizes than the sufficient theoretical bounds.

For example, with zero-based leaves on nine points, $t=2$, $b=0.12$, ten copies each of 3 and 6, insertion of 4 gives $\sum_z [P_{\rm larger}(z)-e^{9b}P_{\rm smaller}(z)]_+$ between 0.209 and 0.210 numerically. A putative 0.1 slack guarantee at that undersized setting would fail. This is a negative control, outside the theorem. Another control makes the heavy path switch, so omitting the depth deletion breaks add/remove adjacency. The program uses standard-library Python only, finite floating-point checks where appropriate and deterministic random seeds.
