# Referee check of the simplified proofs

**The numerical bounds survive.** The draft still needs a fair-coin convention and two conditioning fixes. I read all of `paper.tex` and `SIMPLIFICATION_NOTES.md`. Line numbers refer to `paper.tex`. Keep the separate reconstruction and compiler repairs in `REFEREE_ASTRA.md`.

## Theorem 1 and the erasure cap (218–351, 386–440)

The probability proof is correct. Given the estimates, gaps $a/s,c/s$ admit exactly the integers $a\le J<c$, including ties and endpoints. Thus the probability is $(c-a)_+/s$. Independent batches and fresh oracle coins give conditional variance at most $1/(2s)$. The two absolute gaps share the baseline, but no step assumes they are independent.

For fixed $(z,w)$, Parseval gives $\sum_i\Delta_i^2\le4\operatorname{Var}(g)\le1$. The mask exposes $I$ half the time, so $\mathbb ED\ge2\gamma$. Cauchy–Schwarz gives $\mathbb E\tilde\Delta^{Z_I}\le1/\sqrt n+1/\sqrt{2s}$. Jensen and the reverse triangle inequality give $\mathbb E\tilde\Delta^{-Z_I}\ge2\gamma-1/\sqrt n$. Taking positive parts as in lines 337–349 proves both claims.

**Bounded fair coins.** At $s=2n$, the original exact grid costs $6n$ calls with expected-time rejection sampling. Worst-case bounded fair coins cannot sample a uniform non-dyadic grid. The simplest fix uses $s=2^{\lceil\log_2(2n)\rceil}$, giving $6n\le3s<12n$ with the same bounds. Charge for copying $w$ or fix it as oracle side input. Approximate Algorithm 2's non-dyadic indices to negligible total error separately.

**Optional exact $6n$ fix without discarded calls.** For $s=2n$ let $M=2^{\lceil\log_2 s\rceil}$. In each batch give $M-s$ samples weight $2/M$ and the rest $1/M$. Use the midpoint grid of size $M$. The identity stays exact on this new grid. The weights sum to one and their squares sum to at most $2/M$. Thus the conditional variance of the difference is at most $1/M$. Averaging its second moment gives
$$
\mathbb E\tilde\Delta^{Z_I}\le\sqrt{1/n+1/M}\le\sqrt{3/2}/\sqrt n.
$$
Jensen is unchanged. This beats both advertised constants while keeping every call. Retain the original general-$s$ proof for uniform weights.

**The cap works.** Overwrite with a fresh sign at every occurrence, including repeats. Each step has half the expected effect of flipping. Telescoping gives flip advantage $>2/(1000k)$, so the weaker $\gamma=1/(2000k)$ suffices. Couple the prefix off $I$ and charge at most $(k-1)/(2n)$ for collisions in each direction. For $1\le k\le e^{-\varepsilon}\sqrt n/5000$, the privacy gap times $\sqrt n$ exceeds
$$
3.5e^\varepsilon-2.5-(1+e^{-\varepsilon})/10000-1/15000
> e^\varepsilon-0.0003.
$$
This proves Alice's side. Use the repaired parameters for Bob before claiming an error constant.

## Theorem 3A (456–511)

**The Fejér proof works for every $n\ge1,\varepsilon>0$.** Fix $(R,I,Y)$ with $R_I=1$. The two signed sums have identical continuous laws, so the difference of acceptance probabilities is the mass of $[-1,1)$. Otherwise the gap is zero. Correct line 467 to $\|Y-Y^{(i)}\|_1=2$. Both individual norms equal $n$.

The tent is the convolution of two unit boxes centered at zero. Its transform is $\operatorname{sinc}^2(t/2)$ with $\operatorname{sinc}(x)=\sin(x)/x$ and value one at zero. It is integrable, so inversion with $1/(2\pi)$ and Fubini apply. Independence gives $(1+b^2t^2)^{-m}$. The product is even and nonnegative. On $|t|\le T$, sinc is at least $1-t^2/24\ge23/24$, and $\log(1+x)\le x$ gives the lower bound $e^{-mb^2t^2}\ge e^{-(t/T)^2}$. The cubic Taylor lower bound for $e^{-u^2}$ integrates to $1-1/3+1/10-1/42=26/35$. The coefficient is $529\cdot26/(576\cdot35\pi)>0.217$. Multiplying by $T/2$ and using $m\le n$ proves the strict claim. The fixed-privacy asymptotic constant also checks out.

Line 463 rules out a **universal** contradiction from that advantage alone. Write “fixed positive $\varepsilon$” for matching rates. The ratio diverges as $\varepsilon\to0$. Linear time here counts real operations.

For literal bitstrings at every parameter, put $t_0=\min(1,\varepsilon/(2\sqrt n))$. Round each observation to the nearest dyadic mesh of step $h\le t_0/(100n\varepsilon)$ and clip at an outward grid point beyond $1+b\ln(1000n/t_0)$. This preserves pure DP. Clipping costs at most $t_0/1000$ by a union bound. Each nonempty statistic shifts by at most $nh/2$ otherwise and has density at most $\varepsilon/4$ by convolution. Together the two threshold crossings cost at most $t_0/200$. The original advantage exceeds $0.1085t_0$, leaving more than $0.1t_0$. Specify bit costs separately.

## Theorem 3B (531–661)

**Line 595 is false as conditioned.** Take $R=0^n$, $n>(K/\varepsilon)^2$, and let Bob return either $Y$ or $-Y$ by fair coin on erasure. Given the sent vector, both choices remain equally likely. Detection is at most $1/2+\eta/8$, below $1-\eta/4$. The large-distance case is invisible in the displayed conditioning.

Condition instead on $(Y,z,R,X_R,\text{Bob's coins})$, including $b$. This fixes the vector and distance and leaves $\xi$ independent. For $m>0$, symmetry bounds each strict tail by $16/K^2=\eta/4$. On $d_H>\tau$, a miss requires $N_A\ge2d_H-\tau>\tau$, even with atoms. Averaging yields $p\ge\beta-\eta/2$.

**Line 624 needs conditional independence given $R$.** The length of $X_{-R}$ reveals $m$. Fix $R$ first. Given the other data before conditioning on $W$, the hidden products are independent fair signs. Adding $W$ leaves a uniform slice and fixes Bob's adaptive subset. Define $E_2$ true for $m=0$ to avoid $0/0$ on line 635. The variance is zero for $m=1$ or $d_H=0$. Otherwise it is $d_H(1-W^2/m^2)(m-d_H)/(m-1)\le d_H$.

The constants work. On $E_1$, $(999\ell)^2\ge128\sqrt n/(\varepsilon\eta^{3/2})\ge16d_H/\eta$. Conditional Chebyshev costs $\eta/4$, and the unconditional noise tail costs $\eta/4$. No independence of distance and noise is needed. Thus $q\ge1-\beta-\eta/2$ and $p+q\ge1-\eta$. Keep both terms in line 533 unless privacy is fixed and $n$ sufficiently large. The integer or adjusted floor-scale discrete tail on line 653 checks out for the ideal law. Retain the prior report's finite simulation qualifications.
