# Referee report on the three tightenings

**Major revision.** Definition 2.2 admits a three-round protocol that publishes every sample. This falsifies Proposition 5.5(2), both blackboard lower bounds and Corollary 3.9 as stated. The scalar KL argument, sequential constants and SCO reduction survive. Line numbers refer to the reviewed paper.tex.

## 1. The blackboard problem precedes Lemma 5.3

**Counterexample (140–157, 481–501).** Pair the users. In round one each sends an independent uniform real in $[0,1]$. In round two each echoes its partner’s real. In round three each sends its raw sample if its partner echoed its own real correctly, and a dummy otherwise.

Fix all other messages as Definition 2.2 requires. The partner’s reply is now a constant. It matches the user's real with probability zero. Thus the user's entire consistency kernel is input-independent, even at $\varepsilon=0$. In the actual interaction every match occurs surely. The null sets discarded at line 486 can contain the entire adaptive transcript. Even standard Borel spaces admit this example.

Take $k=L=3$ and $\varepsilon=1$. With raw samples, estimate all $Y\prod_{a\in S}X_a$ means for $1\le |S|\le L$. The true prefixes have mean $1/(2L)$ for regression and $1/L$ for tagged data. All others have mean zero. Hoeffding and a union bound give exact recovery with $O(L^3\log d)$ samples, contradicting both linear lower bounds. For Corollary 3.9 the same three rounds cost $O(\log^4 d)$.

**Repair.** Countable messages suffice under the current definition. To retain continuous messages, assume standard Borel spaces and require privacy of the actual full transcript for each fixed public seed and neighboring input vectors. Privacy against every adaptive environment also suffices. For finite full-support inputs define
$$a_{i,t}(x)=\Pr_0(X_i=x\mid Z^{(\le t)})/P_0(x).$$
Prefix privacy gives the likelihood bounds by averaging over other inputs. Conditional on the past, private pairs $(X_i,R_i)$ remain independent by induction. Observing simultaneous separate functions updates each pair using only its own new message. This gives the product formula at 495 by change of prior, and 491 by the tower property. State $P_{\bf j}^{(\le L)}=P_{\bf j}$ explicitly for line 516. Both applications satisfy it.

**Constants (341–349, 410–438, 510–569).** With $B(u,v)=u\log(u/v)-u+v$, expansion gives $\tilde\alpha D=\int B(\tilde\gamma,\gamma)dp_0-B(\tilde\alpha,\alpha)$. Curvature $1/t$ gives the stated $1/(2\min(u,v))$ in either direction. Since $m/(2L)\le1/2$, every normalized nonnegative likelihood averages to at least $h=\max(1/2,e^{-\varepsilon})$ under either staircase law when it also satisfies the privacy floor. Thus $e^{-\varepsilon}/h$ and $e^{-\varepsilon}/h^2$ give exactly the two minima for all $\varepsilon>0$. At $k=L$, $\tilde\alpha=1$. Sequentially, fresh users have the same normalization, inactive users cost zero, and disjointness charges at most $n$ users per path. The suffix average and Pinsker step are correct.

## 2. Approximate privacy (394–408, 575–635)

**The exponent and constants check out.** The variance ratio is at most $a+b-m-ab/m\le(\sqrt b-\sqrt a)^2$. The two tail bounds include the singular mass correctly. Line 593 even equals $\max(\Delta_-,\Delta_+)\le\eta$. Case 1 costs less than $0.03$ in TV. Case 2 gives $2\eta\le\varepsilon/2$, hence the stated density bounds. The floor $m/2$ cancels the Taylor factor. With $C=\binom{d-m_{k-1}}q$, the per-user bound is
$$\frac{3}{8L^2 C}\,4\sinh^2(5\varepsilon/4).$$
The TV loss $3/200$ leaves success $391/600$. Pinsker gives $9409/20000$, hence $9409/30000>3/10$. At line 600 choose a seed with uniform-prior average success at least $2/3$, or average throughout. For adaptive simulation, specify jointly measurable densities in the history. Standard Borel messages suffice. Pointwise Lebesgue decomposition alone does not establish that claim for arbitrary spaces.

**A simpler, stronger bound.** Clip directly to $[a,b]=[e^{-\varepsilon},e^\varepsilon]$. The two averaged privacy inequalities give $\Delta_-\le\delta$ and $\Delta_+\le a\delta$ by integrating on the excess and deficit sets. If the clipped mass is below one, mix the clipped density with constant $b$ until normalized. If above one, mix with $a$. This moves mass in only one direction, so TV is at most $\max(\Delta_-,\Delta_+)\le\delta$. The same proof gives $3L^2C/(10\sinh^2(\varepsilon/2))$ for $n\delta\le1/100$, without a case split.

## 3. SCO (251–287, 639–714)

**The geometry holds.** The ambient affine slopes have infinity norm at most one, including all ReLU subgradients at zero. Outside $E_t$ the new argument is at most $(t-2)+(s-1-t)-(s-2)+1/2=-1/2$. The old ReLU is nonnegative. On $E_t$ the increase is at most $1-\langle w^{(t)},X\rangle$. Its gated expectation equals $2^{-t}(1-\sum_{r\le t}w^{(t)}_{j_r})$, even with repeated mass across blocks. The slice gain and geometric tail therefore prove uniqueness and the stated risk bound. Change $>$ to $\ge$ at 659 when the first block is already correct.

The last block alone forces weight above $1/2$ under strict success. The threshold $3/(4L6^L)$, its floor-dependent scaling, tagged contraction $3/(2LC)$ and Bernstein constant 14 all check out. Corollary 3.9 follows for sequential protocols and for the repaired blackboard model. At line 321 specify a fallback valid tuple when independently chosen sets fail to nest.
