# A Hall ratio for pure privacy, the saturation cutoff, and the range of proper costs

Research note, 16 December 2026

## Verdict

I get three results. The first is a constant-factor **unweighted graph characterization**. The second isolates a sharp failure of the original exact fractional clique dimension. The third describes which triples of class size, improper cost and proper cost can occur up to constant factors. All proofs below are arguments in this note. I make no priority claim.

* Take realizable partial labelings on **distinct** sets of exactly $r$ points. Join contradictory labelings. Look for a nonempty finite family in which every independent set has size at most $2^{-r/8}$ times the family size. The largest such $r$, with a one-bit convention, is $\Theta(\mathrm{PRDim})$. There are no weights, repeated vertices, distributions, protocols or auxiliary hypotheses in this test. The family can be required to have at most $\lceil 4n2^{r/4}\rceil$ members on $n$ points in its support union. This is a global test. The threshold is deliberately below saturation.
* In contrast, the original $\mathrm{CD}^*$ at most **two** forces a constant sketch and a uniform cubic bound on the fractional clique profile. Already at **three**, finite classes have unbounded PRDim and the supremum of the profile at **every** $m$ is $2^m$. This answers the uniform-polynomial reading of AMSY Question 6.2 negatively. It does not refute a degree bound allowing an arbitrary class-dependent multiplier.
* Write $L=\log_2 |C|$ and $I,P$ for constant-accuracy improper and proper costs, respectively. For any requested budgets $1\le i\le p\le L$ the minimal necessary tradeoff, up to universal factors, is
  $$i\gtrsim 1+\log_2(L/p).$$
  Precisely, all actual classes obey the corresponding lower bound, and for **each** size $N\ge2$ and $1\le i\le p\le L$ one can realize
  $$I=\Theta(i+\log_2(L/p)),\qquad P=\Theta(p+\log_2(L/p)).$$
  This holds simultaneously for PRDim and pure PAC sample costs at fixed accuracy and privacy. A separate Gaussian argument improves the proper fractional-cover floor from Paper 5 to $\log_2 L-\log_2(1+\log_2 L)-O(1)$.

This describes the attainable costs, including intermediate separations. It does not predict the proper cost of an individual class from just its cardinality and improper cost, or give exact sample constants.

## Sources and conventions

I checked public web and arXiv results through the session date, including searches for fractional clique dimension, the contradiction graph, private representation dimension and point-line communication. A search cannot certify completeness.

* [Beimel, Nissim and Stemmer, Characterizing the Sample Complexity of Pure Private Learners, JMLR 2019](https://www.jmlr.org/papers/v20/18-269.html) give the representation characterization. [Feldman and Xiao, Sample Complexity Bounds on Differentially Private Learning via Communication Complexity](https://arxiv.org/abs/1402.6278) relate it to randomized one-way communication.
* [Alon, Moran, Schefler and Yehudayoff, A Unified Characterization of Private Learnability via Graph Theory, COLT 2024](https://proceedings.mlr.press/v247/alon24a.html) already characterize qualitative pure learnability. See [arXiv §6, Question 6.2](https://arxiv.org/pdf/2304.03996) for the polynomial question. Their fractional clique versus consistency duality and the passage from random samples to weak accuracy are important antecedents. The fractional intermediate bound below is a short quantitative use of those ideas. The extra steps are removal of weights and repeated supports, the sharp saturation counterexample and the converse at two.
* [Göös, Harms, Richter and Sofronova, No Constant-Cost Protocol for Point–Line Incidence, April 2026](https://eccc.weizmann.ac.il/report/2026/049/) prove $\Theta(\log n)$ randomized complexity on $n$-bit integer inputs. Section 5 gives a short shift argument for the lower bound. [Dharangutte and Sanyal, New Lower Bounds for Private PAC Learning](https://arxiv.org/abs/2610.41980) study approximate privacy. I found no resolution of the specific uniform-profile question in the searches.
* I read the supplied [Paper 5](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob05_book.tex), in particular its fractional cover, dual packing, locality barriers and open questions, and checked [Paper 4](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob04_book.tex) on integral distributional packing. An independent set here means simultaneous **exact** consistency on partial data. This differs from pairwise disjointness of approximate error balls. High girth precludes a bounded local witness theorem of the usual kind.

Logs are base two except $\ln$. Concepts are distinct Boolean functions. We assume a nonempty class and distribution-free realizable PAC learning with replacement adjacency, error and failure both $1/4$, and $0<\varepsilon\le1$. Use $\varepsilon n$ as normalized sample cost. The empty class is vacuous if permitted, and a singleton has zero cost. For general sets use finitely supported input laws or countably supported laws and cylinder-measurable random labels. The statements include all discrete laws on countable domains. No assertion concerning joint measurability for arbitrary nonatomic input spaces is needed.

## 1. The unweighted test

Write $K_{a,b}$ for the least list size such that a random list of at most this many hypotheses contains one of error $\le a$ with probability $\ge1-b$ for every target and input law. Its log is PRDim. Hypotheses are arbitrary unless marked proper, in which case they must belong to $C$. Write $M_a$ for the reciprocal of the best minimum probability of error $\le a$ under a single prior on hypotheses. A uniform choice from a successful random list and independent trials from a prior give
$$
 (1-b) M_a\le K_{a,b}\le \lceil 2 M_a\ln(1/b)\rceil .
$$
The 2 permits a nonattained supremum. These bounds hold with either output convention.

For $m\ge1$, let $W_m$ be the supremum over finite probability vectors on realizable partial assignments with at most $m$ entries of
$$
  1/\max_h\Pr_S[h\text{ extends }S].
$$
Here $h$ is arbitrary. This is the AMSY fractional clique number, since pairwise compatible assignments have a common extension. Repeating entries in a dataset has no effect. If one uses exactly $m$ distinct coordinates and $|X|\ge m$, extending smaller assignments along a realizing row can only decrease the maximum, so the two conventions agree. Fair labels give $W_m\le2^m$. Put $\mathrm{CD}^*=\sup\{m:W_m=2^m\}$, using zero for an empty supremum.

**Duality and compactness details.** On finite coordinates the optimum worst-case consistency probability of a random labeling is $1/W_m$. Indeed take the convex hull of consistency vectors, one vector per labeling. If it misses the orthant of vectors with all entries at least $t$, the shortest segment between these two sets strictly separates them by its normal (differentiate squared distance along segments in either set). The normal toward the orthant is nonnegative, so normalizing its sum gives a distribution of tests with maximum success below $t$. The reverse inequality is averaging. This argument also applies to any finite payoff matrix.

For arbitrary coordinates let $\mathcal A$ be the cylinder algebra and work in the compact product $[0,1]^{\mathcal A}$, with one coordinate for each cylinder mass. Impose the cylinder probability inequalities on all finite marginals together with nonnegativity, normalization and consistency. Every finite subsystem has a solution on its finite union of coordinates. For clarity, extend the family of solution sets with the finite intersection property to a maximal such family by the maximal principle (chains have unions). It chooses one side of each binary partition. Successively bisecting each probability interval gives a limit in each coordinate, satisfying every closed finite-coordinate condition. The resulting cylinder masses define a probability law. Indeed the same finite intersection argument on binary coordinates shows that every countable cylinder cover of a cylinder has a finite subcover. Thus the masses are countably additive on the cylinder algebra. Equivalently take outer measure by infima of countable cover sums. It agrees there by the finite subcover property, and splitting covers along any cylinder proves measurability. The sets splitting outer measure additively form a sigma algebra by applying the splitting identity successively to disjoint sets and using countable subadditivity. This also handles lists or any fixed finite alphabet.

Define $D$ as the supremum of $r\ge1$ passing the test in the verdict, or zero if none pass. One may impose or omit the displayed family-size cap. Define $H=\max(D,\mathbf1_{|C|>1})$.

**Theorem 1.** With either convention on the cap,
$$
 H\asymp \log K_{1/4,1/4}\asymp R^\to_{1/3}(\mathrm{EVAL}_C)
 \asymp \varepsilon n_{\rm imp}.
$$
The one-way sender has the row. The same proof allows any fixed error and failure strictly between zero and one half, changing constants. In the list-to-protocol direction first take the union of a constant number of independent lists so that accuracy plus residual failure is strictly below one half. In the privacy upper bound take the list accuracy and the empirical tolerances sufficiently small fractions of the desired accuracy, and the three failure probabilities less than one third of the requested failure.

**Removing weights.** Let $m\ge4$. If some finite restriction on $n\ge16m$ coordinates has $W_m>2^{m/2}$, sample $J=\lceil4n2^{m/2}\rceil$ tests independently from a witnessing distribution. For any fixed labeling the count $Y$ extended has $\mathbb E 2^Y\le\exp(J2^{-m/2})$. Hence
$$
 \Pr[Y\ge 2J2^{-m/2}]\le\exp(-(2\ln2-1)J2^{-m/2})<2^{-n}.
$$
A union bound works. Pad each sampled test to a fresh support of exactly $2m$ coordinates using its realizing row. Even a size-$m$ test has at least $\binom{n-m}m\ge ((n-m)/m)^m$ choices. For $m\ge 4$ this exceeds $J$ at $n=16m$ and the ratio to $n$ increases thereafter (use $15^m> 64m2^{m/2}+1$). The inequality for the binomial follows factor by factor. To ensure that $n$ counts points actually used, require the $j$th padded test to include point $j$ for $1\le j\le n$. There are at least $\binom{n-m-1}{m-1}> n$ choices in each of these steps by the same estimate, so the extra requirement is feasible. Extension never creates consistency with a labeling that failed before. Thus $D\ge2m$ since $2^{1-m/2}\le2^{-m/4}$. This padding argument uses genuine coordinates of the class.

**From the test to a learner.** Suppose $D<\infty$ and choose $m=\max(4,D+1)$. If $|X|<16m$ we can list every row at log cost $<16m$. Otherwise augment any finite witness by unused coordinates if necessary, so the preceding implication gives $W_m\le2^{m/2}$. Take a prior succeeding on all tests with probability $\ge2^{-m/2}$. Drawing $m$ independent labeled examples gives
$$
 \mathbb E_h(1-\mathrm{err}(h))^m\ge2^{-m/2},
 \quad \Pr_h[\mathrm{err}(h)\le1/3]\ge 2^{-m/2}-(2/3)^m.
$$
This is $\Omega(2^{-m/2})$. For countably supported laws use countable sums. Taking $2^{O(m)}$ independent draws gives a list succeeding with probability $\ge 11/12$. For each row and each input law, the expected minimum error is at most $1/3+1/12=5/12$. On a finite matrix, minimize over randomized choices of a message given the public list and the row, and maximize over inputs. The finite duality argument above gives a message rule with error at most $5/12$ on **every** input. For infinite matrices impose the finite-coordinate success conditions on the shared random table of encoders and decoders by the same compactness argument. Independent repetitions and majority reduce the error to any desired fixed $q>0$ at constant cost factor (variance of the mean is at most $1/(4t)$ in $t$ trials).

Conversely any $b$-bit protocol with pointwise error $q$ yields a list of $2^b$ decoder functions. Its expected minimum risk is at most $q$, so failure at accuracy $a$ is at most $q/a$. Also a $(1/4,1/4)$ list gives expected minimum error at most $7/16$ and hence a protocol by the same duality. Take $q\le 1/256$ for a list of accuracy $1/16$, failure $1/16$. For the reverse graph bound take $q\le1/256$ and guess the protocol message uniformly. By Markov and the probability of guessing correctly, this random decoder has probability at least $2^{-b-1}$ of risk at most $1/128$ under every law. Flip each decoder bit independently with probability $1/128$. On the uniform law on a test of $r$ points, at most $r/128$ mistakes gives exact repair probability at least $2^{-r h_2(1/128)}$, where $h_2(t)=-t\log t-(1-t)\log(1-t)$ and $h_2(1/128)<1/8$. Smaller tests are easier by the same calculation. Thus
$$
 W_r\le 2^{b+1+r h_2(1/128)}.
$$
For a family $\mathcal F$ with contradiction graph $G$, its ratio $|\mathcal F|/\alpha(G)$ is at most $W_r$ by the uniform law, where $\alpha(G)$ denotes the independence number. This bounds $D$ by $O(b+1)$. A nontrivial class needs at least two messages and at least two list entries by testing opposite labels at one point.

**Privacy details.** For any learner and fixed database its output law gives each good ball mass at least $(3/4)e^{-\varepsilon n}$, by changing at most $n$ records and averaging over the true samples. Moreover $\varepsilon n\ge\ln3$ for opposite labels at a single point. For the upper bound draw the better list above independently of the data and choose an entry with weight $\exp(-\varepsilon\cdot\#\text{mistakes}/2)$. Both the weight ratio and normalizer ratio are at most $e^{\varepsilon/2}$ for neighbors. All empirical risks are within $1/32$ of their means with probability at least $15/16$ for $n=O(1+\ln K)$ with a sufficiently large constant. Indeed for a centered Bernoulli the log moment generating function starts with value and derivative zero and has second derivative at most $1/4$ (tilted variance), giving two-sided tail $2e^{-2nt^2}$ by exponential Markov and optimization. Union bound over the list. The chance to exceed the best empirical risk by $1/16$ is at most $K e^{-\varepsilon n/32}$ by weight comparison. Adding the three failure probabilities proves the result with $n=O((1+\ln K)/\varepsilon)$. This upper bound also applies to a proper list at the better accuracy. No proper boosting is assumed.

## 2. Saturation breaks exactly at three

### 2.1 A fractional witness in a linear incidence system

Call the positive supports of the rows lines. Suppose distinct lines meet in at most one point. Suppose in a finite system every line has size at least three, every point lies on at least three lines, and every triple on a line can be labeled all negative. Then $W_3=8$. The last condition is automatic at minimum point degree four. For each triple, if there is a point outside it, at most three lines through that point meet the triple. An outside point exists since several distinct lines of size at least three cannot fit on three points.

Choose a line with probability proportional to its size, then three uniform distinct points on it. Let $w_{xy}$ denote the probability that the resulting triple contains the unordered pair $xy$. Then for a size-$s$ line and total incidence count $B$ each pair on it has weight $6/(B(s-1))$, so the sum at each incident point from that line is $6/B$. The pair weights sum to three over unordered pairs.

With probability $1/4$ take this triple and label it all positive or all negative with equal probabilities. With probability $3/4$ use the following path. Let $s_x=\sum_y w_{xy}$. Choose center $x$ with probability $s_x/6$, then two distinct incident lines uniformly without replacement and one uniform other point on each. Label the center positive. With probability half label both ends negative, otherwise choose one end uniformly to be positive and the other negative. These patterns are realizable, using the line toward the positive end, or for the center alone a third line through the center. Linearity keeps both ends off this third line.

For a fixed labeling $u\in\{-1,1\}^X$ the extension indicator equals $2^{-3}\prod_{x\in S}(1+y_xu_x)$, with $y$ the test signs. Every nonconstant coefficient averages to zero. The triple sign has mean zero on each type and support. On a path the center has mean $1$, an end $-1/2$, the center-end product $-1/2$ and the end-end product zero. Conditional on the path type, the probability of center $x$ and end $y$ is $w_{xy}/3$. Consequently each point occurs as an end twice as often as it occurs as a center, and each pair gets coefficient $w_{xy}/4-(3/4)(2w_{xy}/3)/2=0$. This proves the claim.

### 2.2 A uniform bound below three

Suppose $\mathrm{CD}^*\le2$. Work on any finite restriction, identifying duplicate rows. At each column one of the two branches of rows has no complete depth-two binary mistake tree. Otherwise joining the trees at that column gives depth three. Its eight paths are mutually contradictory realizable tests, giving $W_3=8$. Here a complete tree queries a column at each internal node and has a realizing row for each path of answers. In a branch without depth two, any further column splits off at most one row on one of its sides, since two distinct rows can be split again.

Complement columns to make these chosen branches the positive sets $A_x$ of rows. This preserves all contradiction graphs. For any two such sets with at least two common rows, each set difference has size at most one by the preceding split property. Greedily retain a maximal collection of columns whose sets of rows meet pairwise in at most one row. Every omitted column differs from its designated retained representative on at most two rows. On the retained incidence graph no nonempty subgraph has all row degrees at least three and all column degrees at least four, since an induced such restriction would give §2.1 (two rows cannot share two columns). Repeatedly remove a row of degree at most two or a column of degree at most three, orienting its remaining edges outward. Row outdegree is at most two and column outdegree at most three.

Alice sends a hash of her row and hashes of its at most two outgoing retained columns (pad with a dummy). For retained columns use the column itself as representative. Bob tests whether the representative is among those columns or the row among the representative's outgoing neighbors. He toggles the incidence answer for membership in the symmetric difference of at most two exceptional rows, then undoes the original column flip. With independent public uniform hashes into $[14m]$, at most seven comparisons can go wrong per input, each with chance $\le1/(14m)$. Guessing the three transmitted symbols uniformly succeeds on all $m$ coordinates of a size-$m$ test with probability at least $1/(2(14m)^3)$. Therefore
$$W_m\le 2(14m)^3.$$
Every finite test distribution lives on a finite restriction (retain one realizing row per test). The same bound follows for infinite classes. For communication, hashing directly into $[21]$ gives error at most $7/21=1/3$. Each of the three symbols takes five bits, so $R^\to_{1/3}\le15$ on every finite restriction. By §1 compactness applied to the encoder and decoder tables, the same bound holds for infinite classes.

### 2.3 A strict improvement over fair labels at width four

Now suppose the incidence graph is **finite**, with neither a 4-cycle nor a 6-cycle. Then $W_4<16$. The strictness may depend on the size of the graph.

For independent fair signs $u_x$, use the mean-zero polynomial
$$
 F(u)=\sum_{\ell}\sum_{T\subseteq\ell,\ 2\le |T|\le4}\prod_{x\in T}u_x.
$$
Condition on extending a realizable test of four distinct points with $k$ positives, realized by line $\ell_0$. The contribution on that line is $2^k-1-k$. A different line meets the positives in at most one point. If it sees only $z\ge1$ negatives its contribution is $z-1$, by expanding $\prod(1+u_x)-1-\sum u_x$. If it sees one positive and $z\ge1$ negatives its contribution is $z-2\ge-z$. Terms with no negatives on other lines contribute zero. A negative point can be joined to at most one positive by such lines, and on at most one line. Two joins would make a 4- or 6-cycle. Hence the conditional mean is at least
$$ g(k)=2^k-1-k-(4-k)\mathbf1_{k>0}.$$
Its five values are $0,-3,-1,3,11$, of fair binomial mean $5/16$ (the sum is $-12-6+12+11=5$).

On four signs expand $5/16-g(k)$ in squarefree monomials. They are an orthonormal basis by independence and counting, the constant term vanishes, and by symmetry coefficients depend only on degree. Form $G$ on the whole domain with those same coefficients on every subset of degree one through four. Conditioning on any four signs leaves just that four-variable polynomial. Therefore $F+G$ is centered and has conditional mean at least $5/16$ on every such cylinder. Perturb the fair density to $1+\eta(F+G)$, choosing $\eta>0$ small enough to keep it between $3/4$ and $5/4$ everywhere. Every width-four success probability now strictly exceeds $1/16$, and smaller tests have probability at least $3/32$. Finiteness yields a uniform strict gap on this instance.

To exclude saturation at any $m>4$, simply run the same argument at width $m$ using all degrees up to $m$. The lower bound becomes $2^k-1-k-(m-k)\mathbf1_{k>0}$ with fair mean
$$ (3/2)^m-1-m+m2^{-m}>0\qquad(m\ge4). $$
At four this is $5/16$, and the successive difference is positive since $(3/2)^m/2>2$ and the decrease of $m2^{-m}$ is less than one. Smaller tests again have slack. Thus $\mathrm{CD}^*\le3$. This proof does not give a dimension-independent perturbation size on an infinite union.

### 2.4 An explicit extremal family

For a prime $q\ge3$ use points in $\mathbb F_q^3$ and the $q^3$ lines
$$
 \ell_{t,b,c}=\{(x,tx+b,t^2x+c):x\in\mathbb F_q\}.
$$
Every point and line has degree $q$, and a distinct parallel line avoids any triple on a line. Distinct lines meet in at most one point. Three forming a triangle would have distinct directions with a nontrivial linear dependence, impossible by the Vandermonde determinant on $(1,t,t^2)$. Thus §§2.1 and 2.3 give **exactly three**.

For a Boolean hypothesis $h$ of density $s$, let $a_\ell$ be its average on a uniform line. Then
$$\mathbb E a_\ell=s,\qquad \mathbb E(a_\ell-s)^2\le (2/q)s(1-s).$$
Indeed expand $h-s$ in characters $e^{2\pi i\langle v,x\rangle/q}$. These form an orthonormal basis by the geometric series and counting. Averaging over a random base point and the line through it keeps just frequencies $v$ with $v_1+v_2t+v_3t^2=0$. Each nonzero frequency survives at most two directions, proving the bound by squared norms.

Given target $\ell$, sample half the time uniformly on it and half uniformly off it. Single-draw success of $h$ is $(1+Z)/2$ for $Z=(a_\ell-s)/(1-q^{-2})$. Thus $|Z|\le1$, $\mathbb EZ=0$, $\mathbb EZ^2\le1/q$. Accuracy $1/4$ requires $Z\ge1/2$, so one hypothesis covers at most $4/q$ of these tasks. The random list needs $\ge3q/16$ entries. Sending the line gives the matching order of bits. Any public-coin protocol at error $1/3$ also needs $\Omega(\log q)$ bits directly, since the expected maximum of $Z$ among $B$ decoders is at most $\sqrt{B/q}$ by the sum of squares. Proper lists require $\ge3q^3/4$ entries by the uniform law on two distinct points of each line.

Using $m$ independent draws in the same experiment,
$$
 2^m\ge W_m\ge\frac{2^m}{1+(2^m-1-m)/q}.
$$
Indeed average $(1+Z)^m$ and bound each term of degree at least two by its coefficient times $\mathbb EZ^2$. This proves the asserted supremum and rules out any single polynomial $P_3(m)$ valid for all classes of dimension three. Arbitrarily large primes exist since a prime divisor of one plus the product of a finite list escapes that list. A disjoint union of these examples has $W_m=2^m$ as a supremum for all $m$, hence **infinite** fractional clique dimension. There is no contradiction to AMSY's qualitative theorem.

## 3. A stronger proper floor via repeated Gaussian estimates

Work first with a finite class and distinct effective columns (points identified if all rows agree). Put $M=M_a^{\rm prop}$, $0<a<1/2$, and $\gamma=1-2a$. A maximizing proper prior $\mu$ exists since only finitely many balls occur. For each row $c$ there is a probability vector $p_c\le M\mu$ with
$$ c(x)\sum_j p_c(j)j(x)\ge\gamma\quad\text{for all }x $$
in sign notation. Indeed against any input distribution condition $\mu$ on the good ball, then use finite convex separation as in §1 on the payoff vectors of the compact convex set of dominated probabilities. Two distinct columns are separated in $\mu$-disagreement by at least $1/M$ by putting equal mass on the pair for a row that distinguishes them.

Let $v_x(j)=\sqrt{\mu_j}j(x)$ and $w_c(j)=p_c(j)/\sqrt{\mu_j}$, omitting zero masses. Then $\|v_x\|=1$, $\|w_c\|^2\le M$, and the signs of $\langle w_c,v_x\rangle$ recover every bit with margin $\gamma$. The special feature of properness is that these very bits, rescaled by $\sqrt{\mu_j}$, reconstruct the signal itself.

**Lemma.** The number $n_X$ of distinct columns satisfies $\ln n_X=O( M/\gamma^2)$.

Start an estimate $z_0=0$. Under a common reference experiment, add an independent Gaussian $Y_t$ with covariance $\sigma_t^2 I$ to $z_{t-1}$, then round the sum to $z_t$ by taking signs against all $w_j$ and scaling by $\sqrt{\mu_j}$. Here
$$\sigma_t^2=\gamma^2/[2M(t\ln4+\ln8)].$$
For each fixed target $v_x$ seek the event $\|z_t-v_x\|^2\le4^{-t}$ at each step. Conditional on a successful history, change just this step's Gaussian mean to $v_x-z_{t-1}$. Each sign then errs with probability at most $4^{-t}/8$ by the scalar Gaussian tail $\Pr[G\ge u]\le e^{-u^2/2}$ (exponential Markov and completing the square). The expected squared error is at most $4\sum_j\mu_j4^{-t}/8=4^{-t}/2$, so the step succeeds with probability at least half.

Under the reference law the same step has probability at least
$$\tfrac14\exp(-4^{1-t}/\sigma_t^2).$$
Indeed the translated density divided by the centered density is $\exp((\langle Y_t,b\rangle-\|b\|^2/2)/\sigma_t^2)$ for shift $b$. Its second moment is $\exp(\|b\|^2/\sigma_t^2)$, so Cauchy–Schwarz gives this lower bound. Multiply through $T=1+\lceil\log_4 M\rceil$ steps. The prefactor satisfies $4^{-T}\ge 1/(16M)=\exp(-O(M/\gamma^2))$, and the sum in the exponent is bounded by $2M/\gamma^2$ times $\sum_{t\ge1}(t\ln4+\ln8)4^{1-t}=\tfrac{68}{9}\ln2$. Together these give probability at least $\exp(-O(M/\gamma^2))$ for each target. The final events are disjoint, since distinct signals have distance at least $2/\sqrt M$ and final radius is strictly less than $1/\sqrt M$. This proves the lemma.

For the primal VC dimension $d$, testing uniform data on a shattered $d$-set gives $M_a\ge2^{d(1-h_2(a))}$ even improperly. A fixed prediction covers at most $2^{dh_2(a)}$ labelings, by giving every string within $ad$ flips probability at least $2^{-dh_2(a)}$ under independent flips of rate $a$. Also $|C|\le\sum_{j=0}^d\binom{n_X}j\le(n_X+1)^d$. For the first inequality delete a point. Count the union of the two projections once and their intersection once more. The intersection has VC dimension at most $d-1$, giving the bound by Pascal induction from $d=0$ or empty domain. The second follows by encoding a subset as a padded sorted tuple. Thus
$$
 L\le O_a(M\log M),\qquad
 \log M\ge\log L-\log(1+\log L)-O_a(1)
$$
for $|C|\ge2$ (split at $M=L$). Infinite classes cannot have a finite proper cover value. Restrict any putative prior to finite coordinates, choose arbitrarily many distinct rows and enough coordinates to distinguish them, and apply the same bound to the entire finite projection. Group privacy proves proper impossibility.

## 4. Which pairs of costs occur?

For either cost convention in the verdict, $I\le P\lesssim L$ by inclusion and the full list. We give the other necessary bound with constants independent of $N$. Put $U=M_{1/4}^{\rm imp}$ and $M=M_{1/4}^{\rm prop}$. Then $\log U=O(I)$ and $\log M=O(P)$ by §1. The preceding primal bound gives $d=O(I)$. The dual VC dimension $d^*$ is at most $4U$. Indeed on the uniform cube of labels of $d^*$ rows shattered by columns, each good approximation to a row has correlation at least $1/2$ with its coordinate. Orthogonality bounds the sum of squares by one (subtract the orthogonal projection). Average over a prior to get the claim.

Here is a short elementary packing estimate. If $n_X\ge2$, sample $s=\lceil 3M\ln n_X\rceil$ independent rows under the proper prior. The probability of any collision of columns is at most $n_X^2 e^{-s/M}<1$. Thus $n_X\le(s+1)^{d^*}$ by the counting argument of §3. Writing $u=\log n_X$, we get $u\le d^*\log(5Mu)$. Hence $u=O(d^*\log(10Md^*))$ by substituting $v=u/d^*$ and using $\log v\le v/2$ for $v\ge4$. For $n_X=1$ the class has at most two rows. Therefore
$$
 L\le d\log(n_X+1)\le O(I\,2^{O(I)}(P+I))\le P\,2^{O(I)} .
$$
This gives $I\gtrsim 1+\log(L/P)$ when $P\le L$, with the harmless convention $\log^+$ if normalized sample costs exceed $L$.

**Matching construction for every cardinality.** Fix $N\ge2$, $L=\log N$ and real $1\le i\le p\le L$. All components use disjoint domain blocks, extending each function by zero outside its block. For bounded $L<512$ just take $N$ point functions, absorbing the finite range into the constants. This shortcut can cost a factor of order $512$ in the universal $\Theta$ constants when $i=p=L$ approaches $512$ and the improper cost of point functions stays bounded. Otherwise reserve all $2^b$ functions on $b=\min(\lfloor i\rfloor,\lfloor L\rfloor-3)$ bits of domain (that is, $b$ points). This includes the zero function and forces improper cost $\Omega(i)$ by shattering. For $p\ge L/512$ fill out to $N$ with isolated point functions on a new block. Their proper cost is $\Omega(L)$, hence $\Theta(p+\log(L/p))$ by the full list, while their improper cost is bounded. The union of lists suffices for unions of targets. For a common data law including other blocks the same accuracy holds by extending by zero.

For $p<L/512$ reserve also $2^{\lfloor p\rfloor}$ isolated point functions on another block. On a third block of $N$ points assign words of length $T=\lceil4L/\lceil p\rceil\rceil$ over alphabet size $B=2^{128\lceil p\rceil}$ so that distinct words agree in at most $T/16$ positions. Independent uniform words work since the probability for a given pair to violate the bound is at most $2^T B^{-T/16}\le 2^{-7T\lceil p\rceil}$, and there are fewer than $N^2$ pairs.

Include as proper helpers all distinct indicators that a word has a specified symbol in a specified position. This uses at most $TB\le5L2^{L/2}$ rows (since $\lceil p\rceil\le2p$). Together with reserved rows this uses fewer than $N$ for $L\ge512$. Add singleton indicators from the third block until exactly $N$ distinct rows are present. Even if some helpers are singletons there are enough, since that block alone has $N$ possible singletons.

For each added singleton the uniform choice of a position and the corresponding helper containing that point always predicts it correctly and has false-positive probability at most $1/16$ elsewhere. Hence some helper has risk at most $1/16$ under any law. The proper list of helpers and reserved rows has log size $O(p+\log(L/p))$, giving the same sample upper bound by §1. Isolated points force $\Omega(p)$ via their disjoint good balls. Section 3 gives $\Omega(\log L)$ as well for large $L$, so the proper order follows.

Improperly the helpers cost $\log T+O(1)$ bits by sending a position and a constant-range public hash of its symbol, testing block membership first. Singleton indicators need just a public hash of the point. Send a constant-size type tag, and for cube rows send the $b$ bits. This proves the improper upper bound. For its lower bound write $v=\log(L/p)$. The necessary inequality gives $v\le O(I)+\log(P/p)\le O(I)+O(1)+\log(1+v)$, so $I=\Omega(1+v)$. Together with the cube lower bound this proves the claimed simultaneous orders.

For example, bounded improper cost forces proper cost $\Theta(L)$ with constants depending on that bound. At improper cost $\Theta(\log L)$ one can realize both $\Theta(\log L)$ and $\Theta(L)$ proper cost at the same size, and every intermediate order. For infinite classes the proper cost is always infinite. Their improper cost is finite precisely when the unweighted dimension is finite.

## 5. Edge cases and independent checks

* **POINT.** For $N$ singleton indicators, a point mass requires its own proper row. Thus $M^{\rm prop}=N$ and the exact proper list size is $\lceil3N/4\rceil$ by a uniform subset. The private cost is $\Theta(\log N)$ for $N\ge2$. A public uniform hash to 256 bins, sending the target bin, has pointwise error at most $1/256$ on any domain. On a countably infinite domain a countable output alphabet cannot suffice for pure privacy. More generally a prior on a countable hypothesis family has a finite subset of mass above $1-1/M$ if every ball has mass at least $1/M$. Two points with the same pattern there must agree under every target by the two-point test. Finitely many patterns force finitely many distinct targets. This explains the output-space convention.
* **Thresholds.** For $N$ ordered cutoffs and $d=\lfloor\log N\rfloor$, binary search among $2^d$ rows gives mutually contradictory paths and $W_d=2^d$. The repair bound gives $\Omega(d)$ communication and improper samples at unit privacy. The row list is an upper bound. An interior threshold is isolated properly by its adjacent points across the cut, and extreme cutoffs by the corresponding endpoint when both constant cutoffs occur. Infinite ordered families contain arbitrarily long finite chains.
* **Full cube and reversed INDEX.** $d$ independent coordinates have $W_d=2^d$. Transposing gives $d$ rows with all $2^d$ patterns as points. The dual orthogonality bound in §4 gives $M\ge d/4$, and the row list costs $\log d$. The distinction is essential for communication direction.
* **Rational lines.** Let $\mathrm{LINE}_{\mathbb Q}$ consist of graphs $y=ax+b$ over the rationals. Adding vertical lines cannot help improperly. It is not enough to assert that a finite-field plane embeds over the rationals. The following direct integer experiment avoids such an assumption.

Take $k\ge2$, $\Delta=k!$, $A=k^2\Delta$ and $B=k^3\Delta$. Choose $a,b$ independently uniformly from $[A],[B]$. The task distribution chooses $x\in[k]$ uniformly and gives equal weight to $(x,ax+b)$ and $(x,ax+b+\Delta)$, with labels one and zero. For any Boolean decoder $h$ put
$$
 Z=\frac1k\sum_{x=1}^k\left[h(x,ax+b)-h(x,ax+b+\Delta)\right].
$$
Success is $(1+Z)/2$. For $x\ne x'$ shift $(a,b)$ by $(t,-xt)$ with $t=\Delta/(x'-x)$ an integer. It preserves the first height and raises the second by $\Delta$. The shifted uniform box differs in total variation by at most $|t|/A+x|t|/B\le2/k^2$ by overlapping intervals. Apply this to the product of the first bracket (bounded in absolute value by one) and the unshifted $h$ at the second height. Thus the absolute cross expectation of the brackets is at most $4/k^2$. We may extend $h$ arbitrarily outside the grid. Diagonal terms are at most one, so $\mathbb E Z^2\le1/k+4/k^2$. The same squared-sum argument as §2.4 gives $\Omega(\log k)$ one-way bits and list log size. Integers used have $O(k\log k)$ bits, yielding $\Omega(\log n)$ on $n$-bit boxes by choosing $k$ of order $n/\log n$. Even interactive protocols obey a logarithmic lower bound here. Each accepting deterministic transcript is a rectangle by induction on the messages (append the answer bit). Its signed difference between the two experiments is at most $\sqrt{\mathbb E Z^2}$ by taking $h$ the point-side indicator and multiplying by the row-side indicator. Sum over transcripts and average public coins. This is consistent with the 2026 result cited above.

On just these $AB$ rows and the finite grid of all sampled points, use a public prime modulus chosen among sufficiently many small primes, and send the two residues. Here are details avoiding any prime density assumption. For $n$-bit inputs, a nonzero difference $y-ax-b$ has at most $2n+2$ distinct prime divisors by size. At least $s$ primes lie below $2s^3$ for all sufficiently large $s$. Indeed $\binom{2u}u\ge 4^u/(2u+1)$, and each prime contributes a power at most $2u$, since in the factorial valuations each floor difference at each power is at most one. Hence $(2u)^{\pi(2u)}\ge4^u/(2u+1)$, and take $u=s^3$. Choose uniformly from the first $s=12(n+1)$ primes, adjusting bounded cases directly. Two residues cost $O(\log n)$ bits and the false-positive probability is below $1/3$. Thus the finite grid has improper cost $\Theta(\log k)$ while any two on-line points force its unique proper row and proper cost $\Theta(\log(AB))=\Theta(k\log k)$ (bound $k!$ between $(k/2)^{\lfloor k/2\rfloor}$ and $k^k$). On the full rational domain both costs are infinite.

## 6. What remains

The Hall test is an extremum over potentially very large finite families. It gives no polynomial-time method, bounded-size forbidden list, or row-local shattering formula. The profile supremum rules out a common polynomial for dimension three. It leaves open here whether every single finite-$\mathrm{CD}^*$ class has a bound $A_C(1+m)^{f(\mathrm{CD}^*)}$ with unrestricted $A_C$. The proper floor still has one iterated log of slack at the level of log fractional cover. Exact-accuracy proper derandomization, a structural predictor of each individual proper cost without a representation optimization, and exact dependence on vanishing error or confidence are outside these results.

On the four-point cube, for example, the exact minimum list size at the inclusive $1/4$ threshold is **six**. The minimal good sets are edges, since some point has mass at most $1/4$ and weights $(1,3,3,3)/10$ isolate any desired flip. A perfect matching forces at least six entries. A uniform six-subset of the eight even-parity vertices hits each edge with probability $3/4$. The strict threshold would change the answer. This is a useful check on numerical enumeration.

The companion [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-07/astra/verify.py) uses exact finite certificates. It checks small cases and algebraic identities, not the general asymptotic proofs.
